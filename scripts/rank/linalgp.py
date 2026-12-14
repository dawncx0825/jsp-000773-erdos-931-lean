"""Dense linear algebra mod a prime, numpy only (no python-flint).

Reduced row echelon form is unique and so is the inverse, so these give exactly the
same pivot columns and the same inverse as any correct implementation.
Entries stay below P, products below P^2 < 2^63, so int64 is safe for P = 100003.
"""
import numpy as np

def rref_pivots(M, P):
    """Pivot columns and rank of M (list of rows), by Gauss-Jordan mod P."""
    A = np.array(M, dtype=np.int64) % P
    rows, cols = A.shape if A.ndim == 2 else (0, 0)
    piv, r = [], 0
    for c in range(cols):
        if r >= rows:
            break
        nz = np.nonzero(A[r:, c])[0]
        if nz.size == 0:
            continue
        i = r + int(nz[0])
        if i != r:
            A[[r, i]] = A[[i, r]]
        A[r] = A[r] * pow(int(A[r, c]), P - 2, P) % P
        col = A[:, c].copy()
        col[r] = 0
        nzr = np.nonzero(col)[0]
        if nzr.size:
            A[nzr] = (A[nzr] - col[nzr, None] * A[r][None, :]) % P
        piv.append(c)
        r += 1
    return r, piv

def inv_modp(M, P):
    """Inverse of the square matrix M mod P, as a list of rows.  Raises on singular."""
    n = len(M)
    A = np.concatenate([np.array(M, dtype=np.int64) % P, np.eye(n, dtype=np.int64)], axis=1)
    for c in range(n):
        nz = np.nonzero(A[c:, c])[0]
        if nz.size == 0:
            raise ValueError('singular mod P')
        i = c + int(nz[0])
        if i != c:
            A[[c, i]] = A[[i, c]]
        A[c] = A[c] * pow(int(A[c, c]), P - 2, P) % P
        col = A[:, c].copy()
        col[c] = 0
        nzr = np.nonzero(col)[0]
        if nzr.size:
            A[nzr] = (A[nzr] - col[nzr, None] * A[c][None, :]) % P
    return [[int(x) for x in row] for row in A[:, n:]]
