"""La formula di A365510 calcolata in quattro modi diversi, confrontati tra loro e con i termini pubblicati.

Serie con termine noto a(0) = 1 (l'albero vuoto). L = 1/(1-x).
    sistema       A = 1 + x*A*G,  G = 1 + x*G + x*(A-1)*L
    forma chiusa  A = (1-3x+3x^2 - sqrt((1-5x+5x^2)(1-x+x^2)))/(2x^2)
    ricorrenza    (n+2)a(n) = 3(2n+1)a(n-1) - 11(n-1)a(n-2) + 5(2n-5)a(n-3) - 5(n-4)a(n-4)   per n > 4
    da A004148    a(n) = somma per k=1..n di binomiale(n-1,k-1)*A004148(k)

Uso: python a_formula.py [N]     (1000 se manca)
"""
import sys

from motivi import PUBBLICATI, leggi_n


def radice(p):
    """Radice quadrata di una serie a coefficienti interi che comincia con 1. Si ferma se un termine non e' intero."""
    s = [1]
    for n in range(1, len(p)):
        r = p[n] - sum(s[i] * s[n - i] for i in range(1, n))
        assert r % 2 == 0
        s.append(r // 2)
    return s


def sistema(N):
    A, G = [1], [1]
    for n in range(1, N + 1):
        A.append(sum(A[i] * G[n - 1 - i] for i in range(n)))
        G.append(G[n - 1] + sum(A[1:n]))      # x*(A-1)*L: somma di A(1)..A(n-1)
    return A


def chiusa(N):
    zeri = [0] * N
    S = radice([1, -6, 11, -10, 5] + zeri)             # (1-5x+5x^2)(1-x+x^2) sviluppato
    num = [u - v for u, v in zip([1, -3, 3] + zeri, S)]
    assert num[0] == num[1] == 0 and all(v % 2 == 0 for v in num)
    return [v // 2 for v in num[2:]]


def ricorrenza(N):
    a = [1, 1, 2, 5, 14][:N + 1]
    for n in range(5, N + 1):
        r = 3 * (2*n + 1) * a[n-1] - 11 * (n - 1) * a[n-2] + 5 * (2*n - 5) * a[n-3] - 5 * (n - 4) * a[n-4]
        assert r % (n + 2) == 0
        a.append(r // (n + 2))
    return a


def a004148(N):
    """Dalla definizione nel titolo di A004148: s(n+1) = s(n) + somma per k=1..n-1 di s(k)*s(n-1-k)."""
    s = [1, 1]
    for n in range(1, N):
        s.append(s[n] + sum(s[k] * s[n - 1 - k] for k in range(1, n)))
    return s[:N + 1]


def binomiale(N):
    s, riga, a = a004148(N)[1:], [1], [1]                # riga = binomiale(n-1, k-1) per k = 1..n
    for _ in range(N):
        a.append(sum(b * v for b, v in zip(riga, s)))
        riga = [1] + [u + v for u, v in zip(riga, riga[1:])] + [1]
    return a


if __name__ == "__main__":
    N = leggi_n(1000)
    noti = min(N, len(PUBBLICATI))
    A = sistema(N)
    confronti = {
        f"termini pubblicati, n = 1..{noti}": A[1:noti + 1] == PUBBLICATI[:noti],
        "forma chiusa": A == chiusa(N),
        "ricorrenza": A == ricorrenza(N),
        "somma su A004148": A == binomiale(N),
    }
    print(f"A365510, n = 0..{N}")
    for nome, uguali in confronti.items():
        print(f"  sistema e {nome}: {'uguali' if uguali else 'DIVERSI'}")
    print(f"  da a({noti + 1}):", ", ".join(map(str, A[noti + 1:noti + 6])))
    ok = all(confronti.values())
    print("ESITO:", "tutto torna" if ok else "NON TORNA")
    sys.exit(not ok)
