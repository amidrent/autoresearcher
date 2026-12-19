"""Exercise the public gate against real, isolated indexes and commit graphs."""

import hashlib
import os
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

from verification.gates import verify_public_hygiene as gate

ROOT = Path(__file__).resolve().parents[2]
GATE = Path("verification/gates/verify_public_hygiene.py")
HASH_ENV = "AR_PRIVATE_HYGIENE_HASHES"
EMAIL = "reader" + "@example.org"
OTHER = "editor" + "@example.org"
DOMAIN = "@users.noreply.github.com"
NOREPLY = "contributor" + DOMAIN
SECRET = "gh" + "p_" + "A2" * 10
MARKER = "vellum" + "cobalt"
ICON = "icons/128x128" + "@2x.png"


def digest(token):
    return hashlib.sha256(token.encode()).hexdigest()


def private_file(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")
    path.chmod(0o600)
    return path


class Repo:
    def __init__(self, tmp):
        self.root = tmp / "repo"
        self.root.mkdir()
        self.home = tmp / "home"
        self.home.mkdir()
        self.default = self.home / ".local/state/autoresearcher/private-hygiene-hashes.txt"
        self.hashes = tmp / "private hashes"
        self.env = {
            "PATH": os.environ["PATH"], "HOME": str(self.home), "LANG": "C.UTF-8",
            "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1",
            "GIT_ALLOW_PROTOCOL": "file", "GIT_TERMINAL_PROMPT": "0",
            "GIT_AUTHOR_NAME": "Writer", "GIT_COMMITTER_NAME": "Editor",
            "GIT_AUTHOR_EMAIL": NOREPLY, "GIT_COMMITTER_EMAIL": NOREPLY,
        }
        self.git("init", "-q", "-b", "main")

    def run(self, *cmd, code=0, **env):
        result = subprocess.run(
            cmd, cwd=self.root, env=self.env | env, capture_output=True, text=True, timeout=45,
        )
        assert result.returncode == code, (result.stdout, result.stderr)
        return result.stdout + result.stderr

    def git(self, *args, **env):
        return self.run("git", "-c", f"safe.directory={self.root.resolve()}", *args, **env).strip()

    def stage(self, rel, data="safe"):
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data.encode() if isinstance(data, str) else data)
        self.git("add", "-f", "--", rel)
        return path

    def commit(self, message="snapshot", **env):
        self.git("commit", "-q", "--allow-empty", "-m", message, **env)
        return self.git("rev-parse", "HEAD")

    def audit(self, *args, **options):
        cmd = (ROOT / GATE, "--root", self.root, *args)
        normal = self.run(sys.executable, "-B", *cmd, **options)
        optimized = self.run(sys.executable, "-B", "-O", *cmd, **options)
        assert normal == optimized
        return normal

    def outgoing(self, base, *args, **options):
        return self.audit("--check-range", base + "..HEAD", *args, **options)


@pytest.fixture
def repo(tmp_path):
    return Repo(tmp_path)


def test_clean_gate_sources_and_exact_retina_spans(repo):
    repo.stage("test_public_hygiene.py", Path(__file__).read_bytes())
    repo.stage(GATE, (ROOT / GATE).read_bytes())
    repo.stage("apps/studio/src-tauri/" + ICON, '"' + ICON + '"')
    retina = "icons/A-b_c.1" + "@3x.png"
    repo.stage(retina, "\n".join(prefix + retina for prefix in ("", " ", "'", "(", "=", ",", "a/")))
    assert "4 indexed blobs verified, 0 violations" in repo.audit()


@pytest.mark.parametrize("rel, content, rule", [
    ("bare" + "@2x.png", "", "personal_email"),
    ("icons/" + EMAIL, "", "personal_email"),
    (EMAIL + "/" + ICON, "", "personal_email"),
    (ICON + "/extra", "", "personal_email"),
    ("icons/name" + "@4x.png", "", "personal_email"),
    ("doc", '"' + ICON + '" ' + EMAIL, "personal_email"),
    ("doc", "prefix" + ICON, "personal_email"),
    ("doc", "bare" + "@3x.png", "personal_email"),
    ("doc", "icons/" + EMAIL, "personal_email"),
    ("doc", ICON + ".jpg", "personal_email"),
    ("doc", "icons/" + SECRET + "@2x.png", "secret_token"),
    ("icons/" + SECRET + "@3x.png", "", "secret_token"),
    ("doc", "/ho" + "me/person/" + ICON, "host_unix_path"),
    ("prefix /ho" + "me/person/" + ICON, "", "host_unix_path"),
])
def test_retina_is_not_a_path_line_or_rule_exemption(repo, rel, content, rule):
    repo.stage(rel, content)
    report = repo.audit(code=1)
    assert f"[{rule}]" in report
    assert SECRET not in report and EMAIL not in report
    if rule != "personal_email":
        assert "[personal_email]" not in report


def test_default_optional_explicit_required_and_cli_wins(repo):
    repo.stage("file", MARKER)
    repo.audit()
    repo.audit("--private-denylist", repo.hashes, code=2)
    repo.audit(code=2, **{HASH_ENV: ""})
    private_file(repo.default, "# local\n\n" + digest(MARKER) + "\n")
    assert "[private_denylist]" in repo.audit(code=1)
    private_file(repo.hashes, digest("unrelated"))
    repo.audit(**{HASH_ENV: str(repo.hashes)})
    repo.audit("--private-denylist", repo.hashes, **{HASH_ENV: "nonexistent"})
    repo.audit("--private-denylist", "", code=2, **{HASH_ENV: str(repo.hashes)})


@pytest.mark.parametrize("bad", ["", "  \n# nothing\n", "A" * 64, "a" * 63, "a" * 65,
                                digest(MARKER) + "\n" + MARKER, " " + digest(MARKER)])
def test_invalid_explicit_and_existing_default_fail_closed(repo, bad):
    private_file(repo.default, bad)
    for args in ((), ("--private-denylist", repo.default)):
        report = repo.audit(*args, code=2)
        assert "private denylist" in report and MARKER not in report


@pytest.mark.parametrize("kind", ["symlink", "dangling", "directory", "fifo", "unreadable"])
def test_denylist_rejects_unsafe_inputs_without_blocking(repo, kind):
    path = repo.default
    path.parent.mkdir(parents=True)
    if kind == "symlink":
        path.symlink_to(private_file(repo.hashes, digest(MARKER)))
    elif kind == "dangling":
        path.symlink_to(repo.hashes)
    elif kind == "directory":
        path.mkdir()
    elif kind == "fifo":
        os.mkfifo(path, 0o600)
    else:
        private_file(path, digest(MARKER)).chmod(0)
    repo.audit(code=2)
    repo.audit("--private-denylist", path, code=2)


def test_default_requires_single_link_exact_mode_and_owner(repo, monkeypatch):
    path = private_file(repo.default, digest(MARKER))
    repo.audit()
    path.chmod(0o644)
    repo.audit(code=2)
    path.chmod(0o600)
    repo.hashes.hardlink_to(path)
    repo.audit(code=2)
    repo.hashes.unlink()
    monkeypatch.setenv("HOME", str(repo.home))
    monkeypatch.setattr(os, "geteuid", lambda: path.stat().st_uid + 1)
    with pytest.raises(gate.HygieneError, match="owner"):
        gate._load_denylist(None)


def test_opened_denylist_must_still_match_lstat(repo, monkeypatch):
    first = private_file(repo.default, digest(MARKER))
    second = private_file(repo.hashes, digest("different"))
    real_open = os.open
    monkeypatch.setattr(os, "open", lambda path, flags: real_open(second, flags))
    with pytest.raises(gate.HygieneError, match="changed"):
        gate._load_denylist(str(first))


@pytest.mark.parametrize("encoding", ["utf-8", "utf-16", "utf-16-le", "utf-16-be"])
def test_private_unicode_normalization_and_subtokens(repo, encoding):
    fullwidth = "".join(chr(ord(c) + 0xFEE0) for c in MARKER.upper())
    accented = "ré" + "sumé"
    cyrillic = "ЧЕР" + "НОВИК"
    sharp_s = "Stra" + "ße"
    slug = f"{accented}-{cyrillic}_note"
    tokens = [MARKER, accented, cyrillic.lower(), sharp_s.casefold(), slug.casefold()]
    private_file(repo.default, "\n".join(map(digest, tokens + ["xy"])))
    text = f"xy-short\n{fullwidth} {slug} {sharp_s}"
    repo.stage("payload", text.encode(encoding))
    report = repo.audit(code=1)
    assert report.count("payload:2: [private_denylist]") == len(tokens)
    for token in tokens:
        assert digest(token)[:12] in report and digest(token) not in report
        assert token not in report.casefold()
    assert digest("xy")[:12] not in report


def test_retina_never_exempts_private_tokens_in_path_or_text(repo):
    private_file(repo.default, digest(MARKER))
    icon = "icons/" + MARKER + "@3x.png"
    repo.stage(icon, icon)
    report = repo.audit(code=1)
    assert report.count("[private_denylist]") == 2
    assert "[personal_email]" not in report and MARKER not in report


def test_private_path_redacted_for_every_diagnostic_and_staged_bytes_win(repo):
    private_file(repo.default, digest(MARKER))
    path = repo.stage("archive/" + MARKER.upper() + "-note_1/file.pem", MARKER + " " + EMAIL)
    path.write_text("working tree is clean", encoding="utf-8")
    report = repo.audit(code=1)
    assert "<redacted-path>:0: [private_denylist] " + digest(MARKER)[:12] in report
    assert "<redacted-path>:0: [forbidden_key_file]" in report
    assert "<redacted-path>:1: [personal_email]" in report
    assert "<redacted-path>:1: [private_denylist]" in report
    assert MARKER not in report.casefold() and EMAIL not in report
    assert "archive/" not in report


def test_symlink_diagnostics_redact_private_path_and_target(repo):
    private_file(repo.default, digest(MARKER))
    link = MARKER + "-link"
    (repo.root / link).symlink_to("../" + MARKER)
    repo.git("add", "--", link)
    report = repo.audit(code=1)
    assert "<redacted-path>:0: [escaping_symlink]" in report
    assert report.count("[private_denylist]") == 2 and MARKER not in report


def test_verified_corpus_is_not_exempt_from_private_or_secret_rules(repo):
    private_file(repo.default, digest(MARKER))
    text = f"{EMAIL} {MARKER} {SECRET}"
    repo.stage("corpus/paper.tex", text)
    repo.stage("corpus/MANIFEST.md", digest(text) + "  corpus/paper.tex\n")
    report = repo.audit(code=1)
    assert "[personal_email]" not in report
    assert "[private_denylist]" in report and "[secret_token]" in report


def test_range_continuous_inheritance_and_zero_exemption_tip(repo):
    repo.stage("notes", EMAIL)
    repo.stage(OTHER, "text")
    base = repo.commit()
    unclean = repo.commit("untouched")
    repo.git("rm", "-q", "notes", OTHER)
    fixed = repo.commit("clean")
    assert "2 range commits" in repo.outgoing(base, GIT_TEST_ASSUME_DIFFERENT_OWNER="1")
    assert "0 range commits" in repo.outgoing(fixed)
    for head in (base, unclean):
        report = repo.audit("--check-range", f"{base}..{head}", code=1)
        assert report.count("tip:" + head[:12]) == 2
        assert "commit:" not in report
        assert "[personal_email]" in report and OTHER not in report
    repo.stage("notes", EMAIL)
    repo.stage(OTHER)
    # A clean committed tree stays clean even with a dirty index.
    repo.outgoing(fixed, GIT_TEST_ASSUME_DIFFERENT_OWNER="1")


@pytest.mark.parametrize(
    "change", ["reintroduce", "mode", "line", "rename", "filename", "artifact"],
)
def test_changed_fingerprint_is_rejected_even_if_fixed_by_tip(repo, change):
    repo.stage("file", EMAIL)
    base = repo.commit()
    if change == "reintroduce":
        repo.stage("file", "clean")
        repo.commit("fix")
        repo.stage("file", EMAIL)
    elif change == "mode":
        repo.git("update-index", "--chmod=+x", "file")
    elif change == "line":
        repo.stage("file", EMAIL + " edited")
    elif change == "rename":
        repo.git("mv", "file", "other")
    elif change == "filename":
        repo.stage(OTHER)
    else:
        repo.stage(".en" + "v")
    offending = repo.commit("changed")
    repo.git("rm", "-q", "-r", "--cached", ".")
    repo.commit("clean tip")
    report = repo.outgoing(base, code=1)
    assert "commit:" + offending[:12] in report and "tip:" not in report
    assert ("[forbidden_env_file]" if change == "artifact" else "[personal_email]") in report
    assert EMAIL not in report and OTHER not in report


@pytest.mark.parametrize("encoding", ["utf-8", "utf-16", "utf-16-le", "utf-16-be"])
def test_unrelated_edits_and_line_moves_preserve_exact_occurrences(repo, encoding):
    lines = f"{EMAIL}\n{EMAIL}\n"
    repo.stage("file", ("old\n" + lines + "tail").encode(encoding))
    base = repo.commit("published")
    repo.stage("file", ("new\nheading\n" + lines + "changed tail").encode(encoding))
    repo.commit("edit unrelated lines")
    repo.stage("file", "clean")
    repo.commit("remove both")
    assert "2 range commits" in repo.outgoing(base)


@pytest.mark.parametrize("extra", [EMAIL, OTHER], ids=["duplicate", "new"])
def test_extra_violating_line_rejected_in_same_file(repo, extra):
    repo.stage("file", f"header\n{EMAIL}\n")
    base = repo.commit("published")
    repo.stage("file", f"header\n{EMAIL}\n{extra}\n")
    offending = repo.commit("add line")
    repo.stage("file", "clean")
    repo.commit("clean tip")
    report = repo.outgoing(base, code=1)
    assert f"commit:{offending[:12]}:file:3: [personal_email]" in report
    assert report.count("[personal_email]") == 1


def test_removed_duplicate_cannot_recover_its_baseline_exemption(repo):
    repo.stage("file", (EMAIL + "\n") * 2)
    base = repo.commit("published")
    repo.stage("file", EMAIL + "\n")
    repo.commit("remove one copy")
    repo.stage("file", (EMAIL + "\n") * 2)
    restored = repo.commit("restore second copy")
    repo.stage("file", "clean")
    repo.commit("clean tip")
    report = repo.outgoing(base, code=1)
    assert f"commit:{restored[:12]}:file:2: [personal_email]" in report
    assert report.count("[personal_email]") == 1


def test_line_identity_uses_original_bytes_not_lossy_decoded_text(repo):
    repo.stage("file", b"\xff " + EMAIL.encode())
    base = repo.commit("published")
    repo.stage("file", b"\xfe " + EMAIL.encode())
    changed = repo.commit("different invalid byte")
    repo.stage("file", "clean")
    repo.commit("clean tip")
    report = repo.outgoing(base, code=1)
    assert f"commit:{changed[:12]}:file:1: [personal_email]" in report


@pytest.mark.parametrize("encoding", ["utf-16-le", "utf-16-be"])
def test_unaligned_lf_bytes_are_part_of_the_violating_line(repo, encoding):
    # The two adjacent code units contain a spurious LF sequence at an odd byte offset.
    prefix = "\u0a41\u0100" if encoding == "utf-16-le" else "\u4100\u0a01"
    repo.stage("file", (prefix + EMAIL).encode(encoding))
    base = repo.commit("published")
    repo.stage("file", ("changed" + prefix + EMAIL).encode(encoding))
    changed = repo.commit("same line changed")
    repo.stage("file", "clean")
    repo.commit("clean tip")
    report = repo.outgoing(base, code=1)
    assert f"commit:{changed[:12]}:file:1: [personal_email]" in report


def test_multiline_rule_binds_continuation_bytes(repo):
    prefix = "Bo" + "ard\n#"
    repo.stage("file", prefix + "123")
    base = repo.commit("published")
    repo.stage("file", prefix + "456")
    changed = repo.commit("changed continuation")
    repo.stage("file", "clean")
    repo.commit("clean tip")
    report = repo.outgoing(base, code=1)
    assert f"commit:{changed[:12]}:file:2: [local_board_ref]" in report
    assert report.count("[local_board_ref]") == 1


def test_path_rules_ignore_blob_edits_but_symlink_rules_bind_the_full_target(repo):
    name = EMAIL + ".pem"
    repo.stage(name, "one")
    link = repo.root / "link"
    link.symlink_to("../first\n" + EMAIL)
    repo.git("add", "link")
    base = repo.commit("published")
    repo.stage(name, "two")
    repo.commit("edit file under unchanged path")
    link.unlink()
    link.symlink_to("../second\n" + EMAIL)
    repo.git("add", "link")
    changed = repo.commit("different link target")
    repo.git("rm", "-q", "link", name)
    repo.commit("clean tip")
    report = repo.outgoing(base, code=1)
    assert f"commit:{changed[:12]}:link:0: [escaping_symlink]" in report
    assert f"commit:{changed[:12]}:link:2: [personal_email]" in report
    assert "[forbidden_key_file]" not in report and "<redacted-path>" not in report


def test_inheritance_is_rule_specific_and_uses_each_commit_manifest(repo):
    text = f"{EMAIL} {SECRET}"
    repo.stage("corpus/paper.tex", text)
    repo.stage("corpus/MANIFEST.md", digest(text) + "  corpus/paper.tex\n")
    base = repo.commit("allow only the email")
    repo.git("rm", "-q", "corpus/MANIFEST.md")
    offending = repo.commit("unlisted")
    repo.git("rm", "-q", "corpus/paper.tex")
    repo.commit("clean tip")
    report = repo.outgoing(base, code=1)
    assert f"commit:{offending[:12]}:corpus/paper.tex:1: [personal_email]" in report
    assert "[secret_token]" not in report


@pytest.mark.parametrize("side_hit", [False, True])
def test_pre_base_branch_cannot_break_or_claim_baseline_inheritance(repo, side_hit):
    ancestor = repo.commit("shared ancestor")
    repo.stage("file", EMAIL)
    base = repo.commit("published")
    repo.git("switch", "-q", "-c", "side", ancestor)
    if side_hit:
        repo.stage("file", EMAIL)
    side = repo.commit("independent work")
    # The published base is the second parent; the first parent predates its lineage.
    repo.git("merge", "-q", "--no-ff", "main", "-m", "join")
    merge = repo.git("rev-parse", "HEAD")
    repo.git("rm", "-q", "file")
    repo.commit("clean tip")
    if side_hit:
        report = repo.outgoing(base, code=1)
        assert f"commit:{side[:12]}:file:1: [personal_email]" in report
        assert merge[:12] not in report
    else:
        assert "3 range commits" in repo.outgoing(base)


@pytest.mark.parametrize("fixed", [False, True])
def test_merge_requires_every_post_base_parent_to_carry_the_fingerprint(repo, fixed):
    repo.stage("file", EMAIL)
    base = repo.commit("published")
    repo.git("switch", "-q", "-c", "side", base)
    if fixed:
        repo.git("rm", "-q", "file")
    repo.commit("side work")
    repo.git("switch", "-q", "main")
    repo.commit("main work")
    repo.git("merge", "-q", "--no-ff", "-s", "ours", "side", "-m", "join")
    merge = repo.git("rev-parse", "HEAD")
    repo.git("rm", "-q", "file")
    repo.commit("clean tip")
    if fixed:
        report = repo.outgoing(base, "--legacy-header-until", merge, code=1)
        assert f"commit:{merge[:12]}:file:1: [personal_email]" in report
    else:
        repo.outgoing(base)


def test_private_blob_and_path_never_inherited(repo):
    private_file(repo.default, digest(MARKER))
    repo.stage(MARKER + ".txt", MARKER + " " + EMAIL)
    base = repo.commit()
    repeated = repo.commit("no changes")
    repo.git("rm", "-q", MARKER + ".txt")
    repo.commit("clean")
    report = repo.outgoing(base, code=1)
    assert report.count(f"commit:{repeated[:12]}:<redacted-path>:") == 2
    assert report.count("[private_denylist]") == 2 and MARKER not in report
    assert "[personal_email]" not in report
    assert "[private_denylist]" in repo.audit("--check-range", base + ".." + base, code=1)


def test_header_cutoff_exact_published_set_and_strictly_later_commits(repo):
    legacy = {"GIT_AUTHOR_EMAIL": EMAIL, "GIT_COMMITTER_EMAIL": OTHER}
    base = repo.commit(**legacy)
    cutoff = repo.commit("carry", GIT_AUTHOR_EMAIL=OTHER, GIT_COMMITTER_EMAIL=EMAIL)
    repo.commit("valid", GIT_AUTHOR_EMAIL=NOREPLY.upper())
    assert repo.outgoing(base, code=1).count("[personal_email]") == 2
    repo.outgoing(base, "--legacy-header-until", cutoff)
    later = repo.commit("later", **legacy)
    report = repo.outgoing(base, "--legacy-header-until", cutoff, code=1)
    assert report.count(f"commit:{later[:12]}:meta:") == 2
    assert EMAIL not in report and OTHER not in report
    changed = repo.commit("changed case", GIT_AUTHOR_EMAIL=EMAIL.upper())
    report = repo.outgoing(base, "--legacy-header-until", changed, code=1)
    assert f"commit:{changed[:12]}:meta:ae:1: [personal_email]" in report


@pytest.mark.parametrize("header", ["not-an-address", NOREPLY + ".invalid", EMAIL + DOMAIN])
def test_headers_must_be_noreply_addresses_not_just_email_like_substrings(repo, header):
    base = repo.commit()
    repo.commit(GIT_COMMITTER_EMAIL=header)
    report = repo.outgoing(base, code=1)
    assert ":meta:ce:1: [personal_email]" in report and header not in report


def test_legacy_cutoff_is_ancestry_not_traversal_order(repo):
    base = repo.commit(GIT_AUTHOR_EMAIL=EMAIL)
    repo.git("switch", "-q", "-c", "side")
    side = repo.commit("sibling", GIT_AUTHOR_EMAIL=EMAIL)
    repo.git("switch", "-q", "main")
    cutoff = repo.commit("cutoff", GIT_AUTHOR_EMAIL=EMAIL)
    repo.git("merge", "-q", "--no-ff", "side", "-m", "join")
    report = repo.outgoing(base, "--legacy-header-until", cutoff, code=1)
    assert f"commit:{side[:12]}:meta:ae:1: [personal_email]" in report
    assert cutoff[:12] not in report


def test_no_email_exemption_for_names_subject_or_body(repo):
    base = repo.commit(GIT_AUTHOR_EMAIL=EMAIL)
    repo.commit(f"subject {NOREPLY}\n\nbody\n{EMAIL}", GIT_AUTHOR_NAME=EMAIL,
                GIT_COMMITTER_NAME=NOREPLY, GIT_AUTHOR_EMAIL=EMAIL)
    report = repo.outgoing(base, "--legacy-header-until", "HEAD", code=1)
    for key in ("an", "cn", "s", "b"):
        assert f":meta:{key}:" in report
    assert report.count("[personal_email]") == 4
    assert NOREPLY not in report and EMAIL not in report


@pytest.mark.parametrize("legacy", [False, True])
def test_no_rule_or_private_exception_for_either_email_header(repo, legacy):
    private_file(repo.default, digest(MARKER))
    suffix = "@example.org" if legacy else DOMAIN.upper()
    header = MARKER + "." + SECRET + suffix
    headers = {"GIT_AUTHOR_EMAIL": header, "GIT_COMMITTER_EMAIL": header}
    base = repo.commit(**headers)
    repo.commit(f"subject {MARKER}\n\n{MARKER}", GIT_AUTHOR_NAME=MARKER,
                GIT_COMMITTER_NAME=MARKER, **headers)
    args = ("--legacy-header-until", "HEAD") if legacy else ()
    report = repo.outgoing(base, *args, code=1)
    for key in ("an", "ae", "cn", "ce", "s", "b"):
        assert f":meta:{key}:1: [private_denylist] {digest(MARKER)[:12]}" in report
    for key in ("ae", "ce"):
        assert f":meta:{key}:1: [secret_token]" in report
    assert "[personal_email]" not in report
    assert MARKER not in report and SECRET not in report


def test_invalid_ranges_and_cutoffs_fail_closed(repo):
    first = repo.commit("first")
    base = repo.commit("base")
    head = repo.commit("head")
    for invalid in ("", "HEAD", "..HEAD", "HEAD..", "HEAD...HEAD", "HEAD..HEAD..HEAD",
                    "unknown..HEAD", "HEAD..unknown", head + ".." + base):
        repo.audit("--check-range", invalid, code=2)
    repo.audit("--legacy-header-until", "HEAD", code=2)
    for invalid in ("unknown", first, ""):
        repo.outgoing(base, "--legacy-header-until", invalid, code=2)
    repo.audit("--check-range", first + ".." + base, "--legacy-header-until", head, code=2)
    shallow = repo.home / "shallow"
    repo.git("clone", "-q", "--depth=1", repo.root.as_uri(), str(shallow))
    repo.root = shallow
    assert "[shallow_repository]" in repo.outgoing("HEAD", code=2)


def test_make_forwards_private_hashes_to_real_index_in_both_modes(repo):
    for rel in (GATE, Path("Makefile"), Path("verification/lean/lean-toolchain")):
        (repo.root / rel).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / rel, repo.root / rel)
    repo.stage("sample", MARKER)
    cmd = ("make", "--no-print-directory", "verify-public-hygiene")
    options = {HASH_ENV: str(repo.hashes)}
    assert "PUBLIC HYGIENE ERROR" in repo.run(*cmd, code=2, **{HASH_ENV: ""})
    assert "missing private denylist" in repo.run(*cmd, code=2, **options)
    for text in ("", "# only comments\n", "bad hash"):
        private_file(repo.hashes, text)
        assert "PUBLIC HYGIENE ERROR" in repo.run(*cmd, code=2, **options)
    private_file(repo.hashes, digest(MARKER))
    report = repo.run(*cmd, code=2, **options)
    assert "[private_denylist] " + digest(MARKER)[:12] in report and MARKER not in report
    private_file(repo.hashes, digest("irrelevant"))
    report = repo.run(*cmd, **options)
    assert report.count("PUBLIC HYGIENE OK: 1 indexed blobs verified, 0 violations") == 2
    assert report.count("PUBLIC HYGIENE SELF-TEST OK:") == 2
