#!/usr/bin/env python3
"""Deterministic public-repository hygiene & security verifier for aro-discovery.

Audits the exact Git index snapshot (`git ls-files -s -z` + `git cat-file --batch`) or
a target directory during --self-test for:
  - host-specific absolute user/volume paths (Unix home/media/Users, Windows Users)
  - leaked secrets, API keys, private keys, and credentials-in-URLs
  - internal orchestration IDs (thread/project/environment IDs)
  - hardcoded local task-board endpoints and internal board ticket references
  - personal email addresses outside SHA-256-verified primary literature under corpus/
  - forbidden tracked build/credential artifacts (.env, *.pem, *.key, *.olean, .lake)
  - tracked symlinks pointing to absolute paths or escaping the repository root

Every blob is scanned without binary-header skipping or size cutoffs across UTF-8
(including NUL bytes), UTF-16 BOM, UTF-16LE, and UTF-16BE, plus tracked pathnames.

Audit all of HEAD's history with --check-history or outgoing commits and their
release tree with --check-range. Both require full history and read manifests from
each audited commit. Private token hashes are loaded only from an off-Git file.

Diagnostics never echo matched secrets, raw line contents, or sensitive filenames.
Runs identically under `python3 -B` and `python3 -B -O` (no logic relies on `assert`).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import pathlib
import re
import stat
import subprocess
import sys
import tempfile
import unicodedata
from collections import Counter
from collections.abc import Iterable, Iterator
from typing import Literal, NamedTuple

ROOT = pathlib.Path(__file__).resolve().parents[2]

FORBIDDEN_PATH_RES: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("forbidden_env_file", re.compile(r"(?:^|/)\.env(?:\.[^/]+)?$")),
    ("forbidden_key_file", re.compile(r"(?:^|/)(?:id_rsa|id_ed25519|.*\.(?:pem|key|p12|pfx))$")),
    ("forbidden_lean_artifact", re.compile(r"(?:^|/)\.lake(?:/|$)|\.(?:olean|ilean)$")),
)

# Regexes are assembled so this script itself never embeds literal forbidden tokens
# and is audited by the exact same rules with zero self-exemptions.
CONTENT_RULES: tuple[tuple[str, re.Pattern[str]], ...] = (
    (
        "host_unix_path",
        re.compile(
            r"(?<![A-Za-z0-9_.-])(?:/ho" + r"me/[A-Za-z0-9_.-]+"
            r"|/me" + r"dia/[A-Za-z0-9_.-]+"
            r"|/Us" + r"ers/[A-Za-z0-9_.-]+)"
        ),
    ),
    (
        "host_windows_path",
        re.compile(r"[A-Za-z]:\\Us" + r"ers\\[A-Za-z0-9_.-]+"),
    ),
    (
        "file_uri_host",
        re.compile(r"file:///(?:ho" + r"me|me" + r"dia|Us" + r"ers)/"),
    ),
    (
        "secret_token",
        re.compile(
            r"(?:gh" + r"p_[A-Za-z0-9]{20,}"
            r"|github_" + r"pat_[A-Za-z0-9_]{20,}"
            r"|gh" + r"[ousr]_[A-Za-z0-9]{20,}"
            r"|s" + r"k-(?:proj-|ant-)?[A-Za-z0-9_-]{20,}"
            r"|AK" + r"IA[0-9A-Z]{16}"
            r"|AI" + r"za[0-9A-Za-z\-_]{35}"
            r"|xo" + r"x[baprs]-[A-Za-z0-9-]{10,})"
        ),
    ),
    (
        "private_key",
        re.compile(r"-----BEGIN [A-Z0-9 ]*PRI" + r"VATE KEY-----"),
    ),
    (
        "basic_auth_url",
        re.compile(r"https?://[^/\s:@]+:[^/\s:@]+@[^\s]+"),
    ),
    (
        "internal_bb_id",
        re.compile(
            r"\b(?:th" + r"r_[a-z0-9]{8,}"
            r"|pr" + r"oj_[a-z0-9]{8,}"
            r"|en" + r"v_[a-z0-9]*\d[a-z0-9]{5,})\b"
        ),
    ),
    (
        "local_board_ref",
        re.compile(
            r"(?:127\.0\.0\.1:44" + r"100"
            r"|localhost:44" + r"100"
            r"|\bBo" + r"ard\s*#\d+\b)"
        ),
    ),
    (
        "personal_email",
        re.compile(r"(?<![A-Za-z0-9._%+-])[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}"),
    ),
)

CORPUS_EMAIL_ALLOW_PREFIX = "corpus/"

PERSONAL_EMAIL_RE = dict(CONTENT_RULES)["personal_email"]
RETINA_ICON_PATH_RE = re.compile(r"(?:^|/)icons/[A-Za-z0-9._-]+@[23]x\.png$")
RETINA_ICON_LINE_RE = re.compile(r"(?:^|[\s\"'(=,/])icons/[A-Za-z0-9._-]+@[23]x\.png$")
NOREPLY_RE = re.compile(r"[^@\s]+@users\.noreply\.github\.com", re.IGNORECASE | re.ASCII)
TOKEN_RE = re.compile(r"[0-9A-Za-z\u00C0-\u024F\u0400-\u04FF_-]{3,}")
COMBINED_NO_EMAIL_RE = re.compile(
    "|".join(
        f"(?P<{name}>{pat.pattern})"
        for name, pat in CONTENT_RULES
        if name != "personal_email"
    )
)


def _decode_candidate_texts(raw: bytes) -> Iterator[tuple[str, bytes]]:
    """Pair each scan view with its LF code unit so fingerprints use original bytes."""
    if not raw:
        return
    if raw.startswith((b"\xff\xfe", b"\xfe\xff")):
        newline = b"\n\0" if raw.startswith(b"\xff\xfe") else b"\0\n"
        yield raw.decode("utf-16", errors="replace"), newline
    yield raw.decode("utf-8", errors="replace"), b"\n"
    if len(raw) >= 2:
        chunk = raw[:len(raw) - len(raw) % 2]
        yield chunk.decode("utf-16-le", errors="ignore"), b"\n\0"
        yield chunk.decode("utf-16-be", errors="ignore"), b"\0\n"


def _raw_lines(raw: bytes, newline: bytes) -> Iterator[bytes]:
    """Split only at aligned LF delimiters; preserve CR, whitespace and undecodable bytes."""
    start = 0
    for match in re.finditer(newline, raw):
        if match.start() % len(newline) == 0:
            yield raw[start:match.start()]
            start = match.end()
    yield raw[start:]


class HygieneError(Exception):
    """Configuration and input errors with a safe, value-free diagnostic."""


# The blob OID keys the scan cache, never the inheritance decision.
Fingerprint = tuple[str, str, str, bytes, int] | tuple[str, str, str, str, bytes]
Fingerprints = set[Fingerprint]


class Hit(NamedTuple):
    rule: str
    line: int
    detail: str = "hygiene rule violation"
    fingerprint: Fingerprint | None = None

    def for_object(self, entry: Entry, kind: str, data: bytes) -> Hit:
        if self.rule == "private_denylist":
            return self
        key = (entry.rel, entry.mode, self.rule, kind, hashlib.sha256(data).digest())
        return self._replace(fingerprint=key)

    def diagnostic(self, label: str) -> str:
        return f"{label}:{self.line}: [{self.rule}] {self.detail}"


def _validate_file(info: os.stat_result, default: bool) -> None:
    if not stat.S_ISREG(info.st_mode) or info.st_mode & 0o444 == 0:
        raise HygieneError("private denylist must be a readable regular file")
    if default and (
        info.st_uid != os.geteuid() or stat.S_IMODE(info.st_mode) != 0o600 or info.st_nlink != 1
    ):
        raise HygieneError("default private denylist requires owner, mode 0600 and one link")


def _parse_denylist(lines: Iterable[str]) -> frozenset[str]:
    hashes = set()
    for raw in lines:
        line = raw.rstrip("\n")
        if not line.strip() or line.startswith("#"):
            continue
        if not re.fullmatch(r"[0-9a-f]{64}", line):
            raise HygieneError("malformed private denylist")
        hashes.add(line)
    if not hashes:
        raise HygieneError("empty private denylist")
    return frozenset(hashes)


def _load_denylist(explicit: str | None) -> frozenset[str]:
    default = explicit is None
    path = (
        pathlib.Path.home() / ".local/state/autoresearcher/private-hygiene-hashes.txt"
        if explicit is None else pathlib.Path(explicit)
    )
    try:
        before = os.lstat(path)
    except FileNotFoundError:
        if default:
            return frozenset()
        raise HygieneError("missing private denylist") from None
    _validate_file(before, default)
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, encoding="utf-8") as source:
        opened = os.fstat(fd)
        _validate_file(opened, default)
        if not os.path.samestat(before, opened):
            raise HygieneError("private denylist changed while opening")
        return _parse_denylist(source)


def _private_hits(text: str, hashes: frozenset[str]) -> Iterator[Hit]:
    if not hashes:
        return
    normalized = unicodedata.normalize("NFKC", text).casefold()
    for match in TOKEN_RE.finditer(normalized):
        token = match.group()
        parts = re.split("[-_]", token) if "-" in token or "_" in token else ()
        for candidate in (token, *parts):
            if len(candidate) < 3:
                continue
            digest = hashlib.sha256(candidate.encode("utf-8")).hexdigest()
            if digest in hashes:
                line = normalized.count("\n", 0, match.start()) + 1
                yield Hit("private_denylist", line, digest[:12])


def _safe_display_path(rel: str, denylist_hashes: frozenset[str]) -> str:
    """Redact sensitive filenames even in diagnostics for unrelated rules."""
    if any(pat.search(rel) for _, pat in CONTENT_RULES) or any(_private_hits(rel, denylist_hashes)):
        return "<redacted-path>"
    return rel


def _parse_corpus_allowlist(manifest_md: str | None, migration_json: str | None) -> dict[str, str]:
    """Build exact (rel_path -> sha256) map for primary literature under corpus/."""
    allowed: dict[str, str] = {}
    if manifest_md:
        for raw_line in manifest_md.splitlines():
            line = raw_line.strip()
            if len(line) > 66 and line[64:66] == "  ":
                digest, rel = line[:64], line[66:]
                if re.fullmatch(r"[0-9a-f]{64}", digest) and rel.startswith(CORPUS_EMAIL_ALLOW_PREFIX):
                    allowed[rel] = digest
    if migration_json:
        try:
            data = json.loads(migration_json)
        except json.JSONDecodeError as exc:
            print(
                f"warning: ignoring invalid migration manifest JSON ({exc.msg})",
                file=sys.stderr,
            )
            return allowed
        if isinstance(data, dict):
            assets = data.get("assets", [])
            if isinstance(assets, list):
                for item in assets:
                    if not isinstance(item, dict):
                        continue
                    rel = item.get("v2_path", "")
                    digest = item.get("sha256", "")
                    if (
                        isinstance(rel, str)
                        and isinstance(digest, str)
                        and rel.startswith(CORPUS_EMAIL_ALLOW_PREFIX)
                        and re.fullmatch(r"[0-9a-f]{64}", digest)
                    ):
                        allowed.setdefault(rel, digest)
    return allowed


def _git(
    repo_root: pathlib.Path,
    *args: str,
    input: bytes | None = None,
    env: dict[str, str] | None = None,
) -> bytes:
    """Use the same isolated trust boundary for every Git call, including self-tests."""
    return subprocess.run(
        ["git", "-c", f"safe.directory={repo_root.resolve()}", "--no-replace-objects", *args],
        cwd=repo_root, capture_output=True, check=True, input=input, env=env,
    ).stdout


def _batch_read_git_blobs(repo_root: pathlib.Path, shas: list[str]) -> dict[str, bytes]:
    """Read multiple Git blobs in a single deadlock-free `git cat-file --batch` call."""
    unique_shas = list(dict.fromkeys(shas))
    if not unique_shas:
        return {}
    payload = ("\n".join(unique_shas) + "\n").encode("ascii")
    out = _git(repo_root, "cat-file", "--batch", input=payload)
    pos = 0
    blobs: dict[str, bytes] = {}
    for sha in unique_shas:
        nl = out.index(b"\n", pos)
        oid, kind, size = out[pos:nl].decode("ascii").split()
        if oid != sha or kind != "blob":
            raise HygieneError("unexpected Git object")
        end = nl + 1 + int(size)
        if out[end:end + 1] != b"\n":
            raise HygieneError("truncated Git blob")
        blobs[sha] = out[nl + 1:end]
        pos = end + 1
    return blobs


EmailMode = Literal["content", "path", "metadata", "skip"]


def _scan_text(text: str, hashes: frozenset[str], email: EmailMode) -> Iterator[Hit]:
    # No email exemption is allowed to swallow an overlapping secret or private token.
    for match in COMBINED_NO_EMAIL_RE.finditer(text):
        if match.lastgroup:
            first = text.count("\n", 0, match.start()) + 1
            # A whitespace-spanning rule also binds the continuation line(s).
            for line in range(first, first + match.group().count("\n") + 1):
                yield Hit(match.lastgroup, line)
    yield from _private_hits(text, hashes)
    if email != "skip" and "@" in text:
        yield from _email_hits(text, email)


def _email_hits(text: str, email: EmailMode) -> Iterator[Hit]:
    if email == "path":
        icon = RETINA_ICON_PATH_RE.search(text)
        if icon and icon.end() == len(text):
            text = text[:icon.start()]
    for match in PERSONAL_EMAIL_RE.finditer(text):
        # Only the current match may be exempt. Deduplication happens after this check.
        if email == "content":
            start = text.rfind("\n", 0, match.start()) + 1
            if RETINA_ICON_LINE_RE.search(text[start:match.end()]):
                continue
        yield Hit("personal_email", text.count("\n", 0, match.start()) + 1)


class Entry(NamedTuple):
    rel: str
    mode: str
    sha: str


Findings = dict[Entry, tuple[Hit, ...]]
MANIFESTS = ("corpus/MANIFEST.md", "legacy/migration-manifest-r1b.json")


def _path_hits(entry: Entry, hashes: frozenset[str]) -> Iterator[Hit]:
    path = os.fsencode(entry.rel)
    for name, pattern in FORBIDDEN_PATH_RES:
        if pattern.search(entry.rel):
            hit = Hit(name, 0, "forbidden tracked path")
            yield hit.for_object(entry, "forbidden_path", path)
    for hit in _scan_text(entry.rel, hashes, "path"):
        yield hit._replace(line=0).for_object(entry, "path", path)


def _line_hits(entry: Entry, raw: bytes, newline: bytes, hits: Iterable[Hit]) -> Iterator[Hit]:
    # Count a rule once per actual line, not once per match or alternative decoding.
    unique = dict.fromkeys(hits)
    wanted = {hit.line for hit in unique if hit.rule != "private_denylist"}
    if not wanted:
        yield from unique
        return
    digests = {
        number: hashlib.sha256(data).digest()
        for number, data in enumerate(_raw_lines(raw, newline), 1) if number in wanted
    }
    occurrences: Counter[tuple[str, bytes]] = Counter()
    for hit in unique:
        if hit.rule == "private_denylist":
            yield hit
            continue
        digest = digests[hit.line]
        key = (hit.rule, digest)
        occurrences[key] += 1
        yield hit._replace(fingerprint=(entry.rel, entry.mode, hit.rule, digest, occurrences[key]))


def _git_entries(root: pathlib.Path, commit: str | None) -> Iterator[Entry]:
    args = ("ls-tree", "-r", "-z", commit) if commit else ("ls-files", "-s", "-z")
    for record in _git(root, *args).split(b"\0"):
        if not record:
            continue
        header, name = record.split(b"\t", 1)
        mode, second, third = header.decode("ascii").split()
        if not commit and third != "0":
            raise HygieneError("unmerged index")
        yield Entry(os.fsdecode(name), mode, third if commit else second)


def _git_allowlist(root: pathlib.Path, entries: list[Entry]) -> dict[str, str]:
    # Read manifests by OID from this snapshot, never from another commit or the worktree.
    manifests = {e.rel: e.sha for e in entries if e.rel in MANIFESTS and e.mode != "160000"}
    data = _batch_read_git_blobs(root, list(manifests.values()))
    texts = {rel: data[oid].decode("utf-8", errors="replace") for rel, oid in manifests.items()}
    return _parse_corpus_allowlist(*(texts.get(name) for name in MANIFESTS))


def _disk_entries(root: pathlib.Path) -> Iterator[Entry]:
    for base, dirs, files in os.walk(root, followlinks=False):
        dirs[:] = sorted(d for d in dirs if d != ".git")
        for name in sorted(dirs + files):
            path = pathlib.Path(base) / name
            rel = path.relative_to(root).as_posix()
            if path.is_symlink():
                yield Entry(rel, "120000", "")
            elif path.is_file():
                yield Entry(rel, "100644", "")


class Scanner:
    """Cache immutable Git findings, not exemptions or formatted diagnostics."""

    def __init__(self, root: pathlib.Path, hashes: frozenset[str]):
        self.root = root.resolve()
        self.hashes = hashes
        self.cache: dict[tuple[Entry, str | None], tuple[Hit, ...]] = {}

    def _symlink_hits(self, rel: str, target: str) -> Iterator[Hit]:
        if os.path.isabs(target):
            yield Hit("absolute_symlink", 0, "tracked symlink has absolute target")
            return
        try:
            destination = ((self.root / rel).parent / target).resolve()
        except RuntimeError:
            # Older pathlib versions include the potentially sensitive path in loop errors.
            raise HygieneError("cannot resolve tracked symlink") from None
        if not destination.is_relative_to(self.root):
            yield Hit("escaping_symlink", 0, "tracked symlink escapes repository root")

    def _scan_entry(self, entry: Entry, raw: bytes, expected: str | None) -> Iterator[Hit]:
        yield from _path_hits(entry, self.hashes)
        email: EmailMode = "content"
        if entry.mode == "120000":
            for hit in self._symlink_hits(entry.rel, os.fsdecode(raw)):
                yield hit.for_object(entry, "symlink", raw)
        elif expected and hashlib.sha256(raw).hexdigest() == expected:
            email = "skip"
        for text, newline in _decode_candidate_texts(raw):
            hits = _scan_text(text, self.hashes, email)
            if entry.mode == "120000":
                for hit in hits:
                    yield hit.for_object(entry, "symlink", raw)
            else:
                yield from _line_hits(entry, raw, newline, hits)

    def snapshot(self, commit: str | None = None) -> tuple[int, Findings]:
        entries = list(_git_entries(self.root, commit))
        allowed = _git_allowlist(self.root, entries)
        keys = [(e, allowed.get(e.rel)) for e in entries]
        missing = [e.sha for e, h in keys if e.mode != "160000" and (e, h) not in self.cache]
        blobs = _batch_read_git_blobs(self.root, missing)
        findings = {}
        for key in keys:
            entry, expected = key
            if key not in self.cache:
                raw = b"" if entry.mode == "160000" else blobs[entry.sha]
                self.cache[key] = tuple(dict.fromkeys(self._scan_entry(entry, raw, expected)))
            if self.cache[key]:
                findings[entry] = self.cache[key]
        return sum(e.mode != "160000" for e in entries), findings

    def directory(self) -> tuple[int, Findings]:
        allowed = _parse_corpus_allowlist(*(
            p.read_text(encoding="utf-8", errors="replace") if p.is_file() else None
            for p in (self.root / name for name in MANIFESTS)
        ))
        findings = {}
        entries = list(_disk_entries(self.root))
        for entry in entries:
            path = self.root / entry.rel
            raw = os.fsencode(os.readlink(path)) if entry.mode == "120000" else path.read_bytes()
            hits = tuple(dict.fromkeys(self._scan_entry(entry, raw, allowed.get(entry.rel))))
            if hits:
                findings[entry] = hits
        return len(entries), findings

    def diagnostics(
        self, findings: Findings, prefix: str = "", inherited: Fingerprints | None = None,
    ) -> Iterator[str]:
        for entry, hits in findings.items():
            label = prefix + _safe_display_path(entry.rel, self.hashes)
            for hit in hits:
                if not inherited or hit.fingerprint not in inherited:
                    yield hit.diagnostic(label)


def scan_tree(
    repo_root: pathlib.Path, *, use_git: bool = True, denylist_hashes: frozenset[str] = frozenset(),
) -> tuple[int, list[str]]:
    """Scan the Git index or an exported directory (also used by isolated self-tests)."""
    scanner = Scanner(repo_root, denylist_hashes)
    count, findings = scanner.snapshot() if use_git else scanner.directory()
    return count, list(scanner.diagnostics(findings))


def _metadata(root: pathlib.Path, commit: str) -> dict[str, str]:
    fields = ("an", "ae", "cn", "ce", "s", "b")
    fmt = "%x00".join("%" + key for key in fields)
    data = _git(
        root, "show", "-s", "--no-show-signature", "--no-notes", "--encoding=UTF-8",
        "--format=format:" + fmt, commit,
    )
    values = data.decode("utf-8", errors="surrogateescape").split("\0")
    return dict(zip(fields, values, strict=True))


def _check_metadata(
    scanner: Scanner, commit: str, legacy: frozenset[str] = frozenset(),
) -> Iterator[str]:
    for key, value in _metadata(scanner.root, commit).items():
        label = f"commit:{commit[:12]}:meta:{key}"
        header = key in ("ae", "ce")
        # Header policy replaces *only* the email rule. Names and messages get no exemptions.
        hits = _scan_text(value, scanner.hashes, "skip" if header else "metadata")
        for hit in dict.fromkeys(hits):
            yield hit.diagnostic(label)
        if header and not NOREPLY_RE.fullmatch(value) and value not in legacy:
            yield Hit("personal_email", 1).diagnostic(label)


def _shallow(root: pathlib.Path) -> bool:
    return _git(root, "rev-parse", "--is-shallow-repository").strip() != b"false"


def scan_history(
    repo_root: pathlib.Path, denylist_hashes: frozenset[str] = frozenset(),
) -> tuple[int, list[str]]:
    if _shallow(repo_root):
        return 0, ["repo:0: [shallow_repository] --check-history requires a full non-shallow clone"]
    scanner = Scanner(repo_root, denylist_hashes)
    commits = _git(repo_root, "rev-list", "HEAD").decode("ascii").splitlines()
    violations = []
    for commit in commits:
        violations.extend(_check_metadata(scanner, commit))
        _, findings = scanner.snapshot(commit)
        violations.extend(scanner.diagnostics(findings, f"commit:{commit[:12]}:"))
    return len(commits), violations


def _resolve_commit(root: pathlib.Path, ref: str) -> str:
    if not ref or ref.startswith(("-", ".")) or ".." in ref:
        raise HygieneError("invalid commit reference")
    try:
        oid = _git(root, "rev-parse", "--verify", "--end-of-options", ref + "^{commit}")
    except subprocess.CalledProcessError:
        raise HygieneError("unknown commit reference") from None
    return oid.decode("ascii").strip()


def _require_ancestor(root: pathlib.Path, base: str, head: str) -> None:
    try:
        _git(root, "merge-base", "--is-ancestor", base, head)
    except subprocess.CalledProcessError:
        raise HygieneError("range endpoints or legacy cutoff are not in ancestry order") from None


def _legacy_headers(
    root: pathlib.Path, base: str, head: str, cutoff: str | None,
) -> tuple[set[str], frozenset[str]]:
    if cutoff is None:
        return set(), frozenset()
    until = _resolve_commit(root, cutoff)
    _require_ancestor(root, base, until)
    _require_ancestor(root, until, head)
    meta = _metadata(root, base)
    commits = _git(root, "rev-list", f"{base}..{until}").decode("ascii").splitlines()
    return set(commits), frozenset((meta["ae"], meta["ce"]))


def _fingerprints(findings: Findings) -> Fingerprints:
    return {
        hit.fingerprint for hits in findings.values() for hit in hits
        if hit.fingerprint is not None and hit.rule != "private_denylist"
    }


def scan_range(
    root: pathlib.Path, revision: str, cutoff: str | None, denylist_hashes: frozenset[str],
) -> tuple[int, list[str]]:
    if _shallow(root):
        raise HygieneError("[shallow_repository] --check-range requires a full clone")
    left, _, right = revision.partition("..")
    base, head = _resolve_commit(root, left), _resolve_commit(root, right)
    _require_ancestor(root, base, head)
    legacy_commits, emails = _legacy_headers(root, base, head, cutoff)
    graph = _git(root, "rev-list", "--topo-order", "--reverse", "--parents", f"{base}..{head}")
    rows = graph.decode("ascii").splitlines()
    scanner = Scanner(root, denylist_hashes)
    # Reachability from base propagates along parent edges in reverse topological order.
    # Presence in this map denotes ancestry, even when a parent has fixed every hit.
    carried: dict[str, Fingerprints] = {base: _fingerprints(scanner.snapshot(base)[1])}
    violations = []
    for row in rows:
        commit, *parents = row.split()
        legacy = emails if commit in legacy_commits else frozenset()
        violations.extend(_check_metadata(scanner, commit, legacy))
        _, findings = scanner.snapshot(commit)
        desc_parents = [carried[parent] for parent in parents if parent in carried]
        inherited = set.intersection(*desc_parents) if desc_parents else set()
        violations.extend(scanner.diagnostics(findings, f"commit:{commit[:12]}:", inherited))
        if desc_parents:
            carried[commit] = inherited & _fingerprints(findings)

    # Never exempt a release-tree finding, including when the endpoints are identical.
    _, tip = scanner.snapshot(head)
    violations.extend(scanner.diagnostics(tip, f"tip:{head[:12]}:"))
    return len(rows), violations


def _test_rules(secret_gh: str, synth_email: str) -> int:
    secret_oai = "s" + "k-" + "0123456789abcdefghijklmno"
    negative_cases: list[tuple[str, str, str, str]] = [
        ("host_unix_path", "notes.md", "path /ho" + "me/alice/project\n", "host_unix_path"),
        ("host_media_path", "notes.md", "cache /me" + "dia/bob/disk\n", "host_unix_path"),
        ("host_macos_path", "notes.md", "path /Us" + "ers/carol/repo\n", "host_unix_path"),
        ("host_win_path", "notes.md", "path C:\\Us" + "ers\\dave\\repo\n", "host_windows_path"),
        ("file_uri", "notes.md", "file:///ho" + "me/alice/file.txt\n", "file_uri_host"),
        ("gh_token", "cfg.txt", f"token={secret_gh}\n", "secret_token"),
        ("openai_key", "cfg.txt", f"key={secret_oai}\n", "secret_token"),
        ("priv_key", "key.txt", "-----BEGIN RSA PRI" + "VATE KEY-----\n", "private_key"),
        ("basic_auth", "url.txt", "https://user:pass" + "@example.com/repo.git\n", "basic_auth_url"),
        ("bb_thread_id", "log.md", "ref " + "th" + "r_0000000000\n", "internal_bb_id"),
        ("bb_proj_id", "log.md", "ref " + "pr" + "oj_0000000000\n", "internal_bb_id"),
        ("bb_env_id", "log.md", "ref " + "en" + "v_0000000000\n", "internal_bb_id"),
        ("local_board", "doc.md", "http://127.0.0.1:44" + "100/api/board\n", "local_board_ref"),
        ("board_ticket", "doc.md", "See " + "Bo" + "ard #9999 for details\n", "local_board_ref"),
        ("email_leak", "doc.md", f"contact: {synth_email}\n", "personal_email"),
        ("env_file", ".env", "FOO=bar\n", "forbidden_env_file"),
        ("pem_file", "certs/server.pem", "placeholder\n", "forbidden_key_file"),
        ("olean_file", "build/Foo.olean", "placeholder\n", "forbidden_lean_artifact"),
        (
            "disguised_pdf_with_markers",
            "fake.pdf",
            f"%PDF-1.4\n1 0 obj\nкириллица secret {secret_gh}\nendobj\n%%EOF\n",
            "secret_token",
        ),
        ("unlisted_tex_email", "corpus/tex_src/evil.tex", f"{synth_email}\n", "personal_email"),
        ("secret_in_filename", f"docs/{secret_gh}.txt", "benign body\n", "secret_token"),
        ("email_in_pem_filename", f"certs/{synth_email}.pem", "placeholder\n", "forbidden_key_file"),
        (
            "email_filename_plus_body_secret",
            f"docs/{synth_email}.txt",
            f"token={secret_gh}\n",
            "secret_token",
        ),
    ]

    for label, rel, content, expected_rule in negative_cases:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            target = root / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(content, encoding="utf-8")
            _, violations = scan_tree(root, use_git=False)
            if not any(f"[{expected_rule}]" in v for v in violations):
                raise RuntimeError(
                    f"Self-test {label!r} FAILED: expected [{expected_rule}], got {violations!r}"
                )
            for v in violations:
                if secret_gh in v or secret_oai in v or synth_email in v:
                    raise RuntimeError(
                        f"Self-test {label!r} FAILED: sensitive value leaked into diagnostic: {v!r}"
                    )

    return len(negative_cases)


def _test_encodings(secret_gh: str) -> int:
    encoding_cases: list[tuple[str, bytes]] = [
        ("utf16_bom", f"token={secret_gh}\n".encode("utf-16")),
        ("utf16_le_cyrillic", f"секретный токен {secret_gh}\n".encode("utf-16-le")),
        ("utf16_le_over_2mib", ("A" * 1_100_000 + f"\ntoken={secret_gh}\n").encode("utf-16-le")),
        ("utf8_with_nul", f"prefix\x00token={secret_gh}\n".encode("utf-8")),
    ]
    for enc_label, raw_bytes in encoding_cases:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            (root / "notes.bin").write_bytes(raw_bytes)
            _, violations = scan_tree(root, use_git=False)
            if not any("[secret_token]" in v for v in violations):
                raise RuntimeError(f"Self-test {enc_label} FAILED: missed secret_token: {violations}")
            if any(secret_gh in v for v in violations):
                raise RuntimeError(f"Self-test {enc_label} FAILED: secret leaked into diagnostic!")

    return len(encoding_cases)


def _test_symlink() -> None:
    with tempfile.TemporaryDirectory() as td:
        root = pathlib.Path(td)
        lake_link = root / "verification/lean/.lake"
        lake_link.parent.mkdir(parents=True, exist_ok=True)
        os.symlink("/me" + "dia/bob/lean-cache/.lake", lake_link)
        _, violations = scan_tree(root, use_git=False)
        if not any("[forbidden_lean_artifact]" in v for v in violations):
            raise RuntimeError(f"Symlink self-test missed forbidden_lean_artifact: {violations}")
        if not any("[absolute_symlink]" in v for v in violations):
            raise RuntimeError(f"Symlink self-test missed absolute_symlink: {violations}")
        if not any("[host_unix_path]" in v for v in violations):
            raise RuntimeError(f"Symlink self-test missed host_unix_path: {violations}")


def _test_index(secret_gh: str) -> None:
    # A staged secret must be caught even if the working copy is overwritten or deleted.
    with tempfile.TemporaryDirectory() as td:
        root = pathlib.Path(td)
        _git(root, "init", "-q")
        staged = root / "staged_secret.txt"
        staged.write_text(f"token={secret_gh}\n", encoding="utf-8")
        _git(root, "add", "staged_secret.txt")
        staged.write_text("clean on disk\n", encoding="utf-8")
        _, idx_overwritten = scan_tree(root, use_git=True)
        if not any("[secret_token]" in v for v in idx_overwritten):
            raise RuntimeError(f"Git index overwrite self-test missed staged secret: {idx_overwritten}")
        staged.unlink()
        _, idx_deleted = scan_tree(root, use_git=True)
        if not any("[secret_token]" in v for v in idx_deleted):
            raise RuntimeError(f"Git index delete self-test missed staged secret: {idx_deleted}")


def _test_history(synth_email: str) -> None:
    with tempfile.TemporaryDirectory() as td:
        base = pathlib.Path(td)
        root = base / "origin"
        root.mkdir()
        git_env = {
            **os.environ,
            "GIT_AUTHOR_NAME": "ARO Contributor",
            "GIT_AUTHOR_EMAIL": "aro-contributors" + "@users.noreply.github.com",
            "GIT_COMMITTER_NAME": "ARO Contributor",
            "GIT_COMMITTER_EMAIL": "aro-contributors" + "@users.noreply.github.com",
        }
        _git(root, "init", "-q", env=git_env)
        (root / "clean.txt").write_text("clean content\n", encoding="utf-8")
        _git(root, "add", "clean.txt", env=git_env)
        _git(root, "commit", "-q", "-m", "initial clean", env=git_env)
        _, clean_hist = scan_history(root)
        if clean_hist:
            raise RuntimeError(f"Clean history self-test failed: {clean_hist}")

        # Staging a manifest must not exempt an email in a committed, unlisted paper.
        tex = root / "corpus/tex_src/p/paper.tex"
        tex.parent.mkdir(parents=True, exist_ok=True)
        tex_bytes = f"author {synth_email}\n".encode("utf-8")
        tex.write_bytes(tex_bytes)
        _git(root, "add", "corpus/tex_src/p/paper.tex", env=git_env)
        _git(root, "commit", "-q", "-m", "add tex without manifest", env=git_env)
        tex_sha = hashlib.sha256(tex_bytes).hexdigest()
        (root / "corpus/MANIFEST.md").write_text(
            f"{tex_sha}  corpus/tex_src/p/paper.tex\n", encoding="utf-8"
        )
        _git(root, "add", "corpus/MANIFEST.md", env=git_env)
        _, staged_manifest_hist = scan_history(root)
        if not any("[personal_email]" in v for v in staged_manifest_hist):
            raise RuntimeError(
                "Uncommitted index MANIFEST.md improperly suppressed history email violation!"
            )

        # Commit 2: mismatched MANIFEST hash for paper.tex; Commit 3: matching MANIFEST hash.
        # History cache must NOT let Commit 3's match mask Commit 2's mismatch!
        (root / "corpus/MANIFEST.md").write_text(
            f"{'0' * 64}  corpus/tex_src/p/paper.tex\n", encoding="utf-8"
        )
        _git(root, "add", "corpus/MANIFEST.md", env=git_env)
        _git(root, "commit", "-q", "-m", "bad manifest hash", env=git_env)
        (root / "corpus/MANIFEST.md").write_text(
            f"{tex_sha}  corpus/tex_src/p/paper.tex\n", encoding="utf-8"
        )
        _git(root, "add", "corpus/MANIFEST.md", env=git_env)
        _git(root, "commit", "-q", "-m", "fix manifest hash", env=git_env)
        _, mismatched_hist = scan_history(root)
        if not any("[personal_email]" in v for v in mismatched_hist):
            raise RuntimeError(
                "History cache improperly masked older commit with mismatched MANIFEST hash!"
            )

        _test_mixed_subject(root, synth_email, git_env)

        shallow = base / "shallow"
        _git(root, "clone", "-q", "--depth=1", f"file://{root}", str(shallow), env=git_env)
        _, shallow_hist = scan_history(shallow)
        if not any("[shallow_repository]" in v for v in shallow_hist):
            raise RuntimeError(f"Shallow history self-test missed rejection: {shallow_hist}")


def _test_mixed_subject(root: pathlib.Path, email: str, git_env: dict[str, str]) -> None:
    (root / "clean2.txt").write_text("ok\n", encoding="utf-8")
    _git(root, "add", "clean2.txt", env=git_env)
    _git(
        root, "commit", "-q", "-m",
        f"co-authored by {email} and aro-contributors" + "@users.noreply.github.com",
        env=git_env,
    )
    _, violations = scan_history(root)
    if not any(":meta:" in v and "[personal_email]" in v for v in violations):
        raise RuntimeError("GitHub noreply suffix masked another email on the same metadata line!")


def _test_positive() -> None:
    # Benign Python variables, portable paths and SHA-256-verified primary literature.
    with tempfile.TemporaryDirectory() as td:
        root = pathlib.Path(td)
        (root / "learn.py").write_text(
            "env_server = os.environ.get('ARO_LH_STANDALONE')\n"
            "env_guides = os.environ.get('ARO_GUIDES_ROOT')\n"
            "cache = '<lean-cache>/.lake'\n",
            encoding="utf-8",
        )
        tex = root / "corpus/tex_src/paper/main.tex"
        tex.parent.mkdir(parents=True, exist_ok=True)
        tex_bytes = ("\\author{Author\\thanks{author" + "@university.edu}}\n").encode("utf-8")
        tex.write_bytes(tex_bytes)
        tex_sha = hashlib.sha256(tex_bytes).hexdigest()
        (root / "corpus/MANIFEST.md").write_text(
            f"{tex_sha}  corpus/tex_src/paper/main.tex\n", encoding="utf-8"
        )
        _, violations = scan_tree(root, use_git=False)
        if violations:
            raise RuntimeError(f"Self-test positive case FAILED with unexpected violations: {violations}")


def run_self_test() -> None:
    """Negative and positive self-tests proving every hygiene rule triggers accurately."""
    secret = "gh" + "p_" + "A1b2C3d4E5f6G7h8I9j0K1"
    email = "alice" + "@example.org"
    rules = _test_rules(secret, email)
    encodings = _test_encodings(secret)
    _test_symlink()
    _test_index(secret)
    _test_history(email)
    _test_positive()
    print(
        f"PUBLIC HYGIENE SELF-TEST OK: {rules} content/path + {encodings} encoding + "
        "1 symlink + 2 index-snapshot + 3 history (clean/uncommitted-manifest/shallow) + "
        "2 positive controls verified (zero leak echo)"
    )


def _audit(args: argparse.Namespace) -> int:
    hashes = _load_denylist(args.private_denylist)
    if args.self_test:
        run_self_test()
        return 0
    root = args.root.resolve()
    if args.check_range is not None:
        count, violations = scan_range(root, args.check_range, args.legacy_header_until, hashes)
        title = "PUBLIC RANGE HYGIENE"
        units = "range commit and tip tree" if count == 1 else "range commits and tip tree"
    elif args.check_history:
        count, violations = scan_history(root, hashes)
        title, units = "PUBLIC HISTORY HYGIENE", "reachable commits"
    else:
        count, violations = scan_tree(root, denylist_hashes=hashes)
        title, units = "PUBLIC HYGIENE", "indexed blobs"
    if not violations:
        print(f"{title} OK: {count} {units} verified, 0 violations")
        return 0
    summary = f"{len(violations)} violation(s) across {count} {units}"
    print(f"{title} FAILED ({summary}):", file=sys.stderr)
    for violation in violations[:50]:
        print(f"  - {violation}", file=sys.stderr)
    if len(violations) > 50:
        print(f"  ... and {len(violations) - 50} more", file=sys.stderr)
    return 1


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Verify public-repository hygiene across the Git index or committed trees.",
        allow_abbrev=False,
    )
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--self-test",
        action="store_true",
        help="Run negative and positive self-tests in isolated temporary directories.",
    )
    mode.add_argument("--check-range", metavar="BASE..HEAD", help="Audit outgoing commits and tip.")
    parser.add_argument(
        "--legacy-header-until", metavar="COMMIT",
        help="Allow exact base email headers through this ancestor only.",
    )
    parser.add_argument(
        "--private-denylist", default=os.environ.get("AR_PRIVATE_HYGIENE_HASHES"),
        help="Override the off-Git SHA-256 token denylist path.",
    )
    mode.add_argument(
        "--check-history",
        action="store_true",
        help="Audit all commits reachable from HEAD, including metadata (requires a full clone).",
    )
    parser.add_argument(
        "--root",
        type=pathlib.Path,
        default=ROOT,
        help="Repository root to scan (default: auto-detected).",
    )
    args = parser.parse_args()

    if args.legacy_header_until is not None and args.check_range is None:
        parser.error("--legacy-header-until requires --check-range")
    try:
        return _audit(args)
    except HygieneError as exc:
        print(f"PUBLIC HYGIENE ERROR: {exc}", file=sys.stderr)
    except (OSError, ValueError, subprocess.CalledProcessError):
        # OS and Git errors can include sensitive arguments, filenames or input data.
        print("PUBLIC HYGIENE ERROR: cannot read denylist or repository snapshot", file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main())
