"""Branch A: if the five-flip layer has at least 154 words, the seven-flip layer has at most 22 words.

Formula: 23 words chosen in the seven-flip layer (base encoding without seeds) plus
  * all 68 images of every unconditional seed (sets of seven-flip words verified to be unlabelable), and
  * all 68 images of the anchors of every cross-layer certificate whose cost is strictly below 154*Q.
"""
import os, hashlib
import words, cross as J


def build(data, out, common):
    pure, certs = common
    strong, used = J.cross_sets(certs, 154)
    excluded = pure | strong
    print(f'  {used} of {len(certs)} cross-layer certificates have cost < 154*Q -> {len(strong)} forbidden sets; '
          f'{len(excluded)} forbidden sets in total', flush=True)
    base_path = out + '.base'
    words.build(7, 23, '-', base_path, quiet=True)
    rows = open(base_path, encoding='ascii').read().splitlines()
    os.remove(base_path)
    head = rows[0].split()
    extras = [' '.join([*(str(-1 - v) for v in h), '0']) for h in sorted(excluded)]
    head[3] = str(len(rows) - 1 + len(extras))
    blob = ('\n'.join([' '.join(head)] + rows[1:] + extras) + '\n').encode()
    open(out, 'wb').write(blob)
    print(f'  formula: {head[2]} variables, {head[3]} clauses', flush=True)
    return hashlib.sha256(blob).hexdigest()
