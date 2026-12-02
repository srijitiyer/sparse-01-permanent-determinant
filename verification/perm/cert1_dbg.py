import itertools
from cert1 import *
for N0 in itertools.product((LOW, HIGH), repeat=2):
    for Nq in itertools.product((LOW, HIGH), repeat=2):
        ch = thread_children(1, 3, 3, N0, Nq); s = single(ch)
        s2 = two_level_T(1, N0, Nq) if s > 1 else s
        print("L=1 (3,3)", N0, Nq, "single", round(float(s), 6), "certified", round(float(s2), 6))
