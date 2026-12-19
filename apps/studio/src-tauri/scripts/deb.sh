#!/usr/bin/env bash
# Run after cargo build --release --features custom-protocol. Never install as root.
set -euo pipefail
umask 022
cd "$(dirname "$0")/../.."
release="$PWD/src-tauri/target/release"
npm run tauri -- bundle --ci --bundles deb --features custom-protocol --no-binary-patching
shopt -s nullglob
packages=("$release"/bundle/deb/*.deb)
[[ ${#packages[@]} == 1 ]]
deb=${packages[0]}
work=$(mktemp -d "$release/deb-check.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT

# Tauri's ar member headers have six decimal digits for each owner ID. On
# high-UID builders the CLI can succeed but produce an unreadable archive.
if (( $(id -u) > 999999 || $(id -g) > 999999 )); then
  stage=${deb%.deb}
  cp -a "$stage/data" "$work/root"
  cp -a "$stage/control" "$work/root/DEBIAN"
  chmod -R go-w "$work/root"
  chmod 0755 "$work/root/DEBIAN"
  dpkg-deb --build --root-owner-group "$work/root" "$work/studio.deb"
  mv "$work/studio.deb" "$deb"
fi

dpkg-deb --info "$deb"
dpkg-deb --contents "$deb" | tee "$work/contents"
awk '($2 != "root/root" && $2 != "0/0") || $1 ~ /^.....w|^........w/ {exit 1} END {if (!NR) exit 1}' "$work/contents"
[[ $(dpkg-deb -f "$deb" Package) == autoresearcher-research-studio ]]
[[ $(dpkg-deb -f "$deb" Version) == "$(node -p 'require("./package.json").version')" ]]
dpkg-deb --raw-extract "$deb" "$work/check"
(
  cd "$work/check"
  md5sum --check DEBIAN/md5sums
  test -x usr/bin/ar-studio-desktop
  cmp usr/bin/ar-studio-desktop "$release/ar-studio-desktop"
  grep -qx 'Exec=ar-studio-desktop' usr/share/applications/*.desktop
)
sha256sum "$release/ar-studio-desktop" "$deb"
