#!/usr/bin/env python3
"""Re-verify the six statements behind  T(17) <= 322  (every 323 points determine an angle >= 160 degrees):

    five-flip layer >= g   =>   seven-flip layer <= 172 - g          for g = 150, 151, ..., 155.

With the layer caps checked by run_all.py (17, 133, 155, 23) this gives  five + seven <= 172  in every case,
hence at most 17 + 133 + 172 = 322 points.

    python3 verify/run_323.py [--proofs proofs] [--build build] [--jobs N] [--only 150,153]

This is run_324.py applied to the directory data323; the description of what is checked is there.
"""
import os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import run_324

if __name__ == '__main__':
    if not any(a == '--data' or a.startswith('--data=') for a in sys.argv[1:]):
        sys.argv += ['--data', os.path.join(os.path.dirname(HERE), 'data323')]
    sys.exit(run_324.main())
