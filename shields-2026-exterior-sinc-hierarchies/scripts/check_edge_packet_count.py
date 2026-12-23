# The incomplete-packet count J of Lemma 26 (lem:edge-packet, section 7).
#
# Covers the proof's clause "the total loss is O(n^J), the number J of two-solution
# packets from which exactly one member is taken depending only on k".
#
# The count enumerates PARTIAL retention -- at least one pole retained and at least one
# omitted -- so for a two-solution packet it counts exactly the packets from which one
# member is taken.  A packet with BOTH members omitted takes no residue at either,
# produces no 1/f' and no power of n, and is therefore excluded from J.
#
# A mixed term I_{n,l} may retain exactly one of the two boundary roots psi(+w),
# psi(-w), so the BOUNDARY packet can also be left incomplete, and its incomplete
# branch carries 1/f'(psi(±w)) = psi'(w)/(2 kappa_r w), which is Theta(n) on
# |w| = C/n (checked in check_boundary_packet_singularity.py).  The count therefore
# has to admit the boundary pair among the packets.  This script enumerates every
# packet structure and every mixed term and shows that the resulting maximum is
# floor((k-1)/2) + 1 = (k+1)/2 for odd k >= 3 -- a function of k alone, as the proof
# asserts -- and 0 at k = 1, so the printed ceiling k-1 also survives.
#
# Setup.  Near p_r the k+1 enclosed poles are the k-1 inner poles plus the boundary
# pair; they are partitioned into packets (confluent groups), the boundary pair being
# one packet of size 2 and the inner poles forming packets of size 1 or 2 summing to
# k-1.  A term of eq:edge-packet-decomp with l variables left on the outer contour
# takes k-l residues and omits l+1 of the k+1 poles.  Only a packet that is PARTIALLY
# retained (at least one pole retained and at least one omitted) produces a 1/f'
# singularity, so J = #partially-retained packets <= min(k-l, l+1).

from itertools import combinations


def packet_partitions(k):
    """All packet structures on the k+1 enclosed poles at p = p_r.

    Poles 0..k-2 are the inner poles, poles k-1, k the boundary pair.  The boundary
    pair is always one packet; the inner poles split into singletons and pairs.
    """
    inner = list(range(k - 1))
    boundary = (k - 1, k)

    def splits(rest):
        if not rest:
            yield []
            return
        first, tail = rest[0], rest[1:]
        for sub in splits(tail):                      # first is a singleton packet
            yield [(first,)] + sub
        for i, partner in enumerate(tail):            # first pairs with a later pole
            for sub in splits(tail[:i] + tail[i + 1:]):
                yield [(first, partner)] + sub

    for s in splits(inner):
        yield s + [boundary]


def max_J(k):
    """Largest number of partially retained packets over all terms and structures."""
    best, witness = 0, None
    poles = list(range(k + 1))
    for packets in packet_partitions(k):
        for l in range(1, k + 1):                     # mixed terms: l >= 1
            for retained in combinations(poles, k - l):
                R = set(retained)
                J = sum(1 for P in packets
                        if any(p in R for p in P) and any(p not in R for p in P))
                if J > best:
                    best, witness = J, (packets, l, retained)
    return best, witness


def boundary_packet_can_be_incomplete(k):
    """Is there a mixed term retaining exactly one of the two boundary roots?"""
    poles = list(range(k + 1))
    for l in range(1, k + 1):
        for retained in combinations(poles, k - l):
            R = set(retained)
            if (k - 1 in R) != (k in R):
                return True, (l, retained)
    return False, None


for k in (1, 3, 5, 7, 9):
    best, witness = max_J(k)
    can, w = boundary_packet_can_be_incomplete(k)
    print(f"k = {k}:  max J over mixed terms = {best},  k-1 = {k - 1},  "
          f"boundary packet can be incomplete: {can}")
    assert best <= k - 1, f"the printed bound k-1 fails at k={k}: max J = {best}"
    # The point of the row: for every odd k >= 3 the boundary packet really can be
    # the incomplete one, so "the number of inner packets" is not what bounds J.
    if k >= 3:
        assert can, f"expected a mixed term retaining one boundary root at k={k}"
        assert witness is not None
        # and the enumerated maximum is exactly the closed form floor((k-1)/2)+1,
        # so the count is attained, not merely bounded
        assert best == (k - 1) // 2 + 1 == (k + 1) // 2, (k, best)
    else:
        # k = 1: E(p) is empty, k-l = 0 residues are taken, nothing is retained,
        # so no packet is partially retained and J = 0 = k-1.
        assert best == 0

# The sharp closed form: max_l min(k-l, l+1) = floor((k+1)/2) <= k-1 for k >= 3.
for k in (3, 5, 7, 9, 11, 21):
    sharp = max(min(k - l, l + 1) for l in range(1, k + 1))
    assert sharp == (k + 1) // 2, (k, sharp)
    assert sharp <= k - 1, (k, sharp)
print("PASS: J <= min(k-l, l+1) <= floor((k+1)/2) <= k-1 for every odd k >= 3, "
      "and J = 0 = k-1 at k = 1; the bound k-1 survives counting the boundary packet")
print("\nALL PASS")
