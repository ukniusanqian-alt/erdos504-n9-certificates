#!/bin/sh
# Download the certificates and the five proof files from the GitHub release and check their SHA-256.
set -e
BASE="https://github.com/ukniusanqian-alt/erdos504-n9-certificates/releases/download/v1.0"
cd "$(dirname "$0")"
mkdir -p proofs
[ -f certificates.tar.xz ] || curl -L --fail -o certificates.tar.xz "$BASE/certificates.tar.xz"
for f in f3k134 f5k156 f7k24 f7k23-154 half; do
  [ -f "proofs/$f.lrat.xz" ] || curl -L --fail -C - -o "proofs/$f.lrat.xz" "$BASE/$f.lrat.xz"
done
if command -v sha256sum >/dev/null 2>&1; then sha256sum -c SHA256SUMS; else shasum -a 256 -c SHA256SUMS; fi
tar -xJf certificates.tar.xz
echo "ready: now run  python3 verify/run_all.py"
