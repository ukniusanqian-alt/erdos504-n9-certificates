#!/bin/sh
# Download the certificates and the proof files from the GitHub releases and check their SHA-256.
#   sh fetch.sh        everything (about 3.6 GB)
#   sh fetch.sh 321    only what run_321.py needs (about 0.4 GB)
#   sh fetch.sh 322    only what run_322.py needs (about 0.3 GB)
#   sh fetch.sh 323    only what run_323.py needs (about 0.2 GB)
#   sh fetch.sh 324    only what run_324.py needs (about 0.3 GB)
#   sh fetch.sh 327    only what run_all.py needs (about 2.4 GB)
set -e
REPO="https://github.com/ukniusanqian-alt/erdos504-n9-certificates/releases/download"
cd "$(dirname "$0")"
mkdir -p proofs
get() { [ -f "$2" ] || curl -L --fail -C - -o "$2" "$REPO/$1"; }
WHAT="${1:-all}"
: > .fetched
if [ "$WHAT" = all ] || [ "$WHAT" = 327 ]; then
  get v1.0/certificates.tar.xz certificates.tar.xz
  for f in f3k134 f5k156 f7k24 f7k23-154 half; do get "v1.0/$f.lrat.xz" "proofs/$f.lrat.xz"; done
  grep -E ' (certificates\.tar\.xz|proofs/(f3k134|f5k156|f7k24|f7k23-154|half)\.lrat\.xz)$' SHA256SUMS >> .fetched
fi
if [ "$WHAT" = all ] || [ "$WHAT" = 324 ]; then
  get v1.1/certificates-324.tar.xz certificates-324.tar.xz
  for g in 151 152 153 154 155; do get "v1.1/324-$g.lrat.xz" "proofs/324-$g.lrat.xz"; done
  grep -E ' (certificates-324\.tar\.xz|proofs/324-15[1-5]\.lrat\.xz)$' SHA256SUMS >> .fetched
fi
if [ "$WHAT" = all ] || [ "$WHAT" = 323 ]; then
  get v1.2/certificates-323.tar.xz certificates-323.tar.xz
  for g in 150 151 152 153 154 155; do get "v1.2/323-$g.lrat.xz" "proofs/323-$g.lrat.xz"; done
  grep -E ' (certificates-323\.tar\.xz|proofs/323-15[0-5]\.lrat\.xz)$' SHA256SUMS >> .fetched
fi
if [ "$WHAT" = all ] || [ "$WHAT" = 322 ]; then
  get v1.3/certificates-322.tar.xz certificates-322.tar.xz
  get v1.3/322-b133.lrat.xz proofs/322-b133.lrat.xz
  grep -E ' (certificates-322\.tar\.xz|proofs/322-b133\.lrat\.xz)$' SHA256SUMS >> .fetched
fi
if [ "$WHAT" = all ] || [ "$WHAT" = 321 ]; then
  get v1.4/certificates-321.tar.xz certificates-321.tar.xz
  get v1.4/321-a.lrat.xz proofs/321-a.lrat.xz
  get v1.4/321-b.lrat.xz proofs/321-b.lrat.xz
  grep -E ' (certificates-321\.tar\.xz|proofs/321-[ab]\.lrat\.xz)$' SHA256SUMS >> .fetched
fi
if command -v sha256sum >/dev/null 2>&1; then sha256sum -c .fetched; else shasum -a 256 -c .fetched; fi
rm -f .fetched
[ -f certificates.tar.xz ] && tar -xJf certificates.tar.xz
[ -f certificates-324.tar.xz ] && tar -xJf certificates-324.tar.xz
[ -f certificates-323.tar.xz ] && tar -xJf certificates-323.tar.xz
[ -f certificates-322.tar.xz ] && tar -xJf certificates-322.tar.xz
[ -f certificates-321.tar.xz ] && tar -xJf certificates-321.tar.xz
echo "ready: now run  python3 verify/run_all.py,  verify/run_323.py,  verify/run_322.py  and  verify/run_321.py  (and, optionally, verify/run_324.py)"
