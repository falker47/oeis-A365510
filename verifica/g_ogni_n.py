"""Controllo (g): la formula vale per ogni n, per tutti e sei i motivi della voce. Conti esatti, niente numeri con la
virgola.

L'automa di d_automa.py da' un sistema: per ogni stato t la serie F_t degli alberi in quello stato e'
    F_t = x * (somma di F_a * F_b sulle coppie (a, b) che portano in t),    F_0 = 1 (albero vuoto).
Il sistema ha una sola soluzione in serie di potenze: i coefficienti di grado n dipendono solo da quelli piu' piccoli.

Sia A la serie che risolve l'equazione P(x, A) = 0, la (III) di dimostrazione.md, e coincide con il conteggio nei primi
termini: per il lemma di Hensel ce n'e' una sola, ed e' la formula. Per ogni stato si cerca
    q * F_t = c_0 + c_1*A + ... + c_(d-1)*A^(d-1),    q e c_i polinomi in x, d = grado di P in A,
usando i primi termini. Trovati i candidati, il resto e' algebra esatta modulo P(x, A) = 0, e non dipende dai termini usati:
    1. i candidati risolvono il sistema;
    2. sono serie di potenze (coincidono con le F_t calcolate fino a un certo grado);
    3. la loro somma e' A.
Da 1 e 2 i candidati sono proprio le F_t, e da 3 la serie degli alberi che evitano il motivo e' A, per ogni n.

Uso: python g_ogni_n.py     (serve python-flint)
"""
import sys

from flint import fmpq_mpoly_ctx, fmpq_poly, fmpz_mat, nmod_mat

from d_automa import automa
from motivi import MOTIVI, leggi

X = fmpq_poly([0, 1])
UNO = fmpq_poly([1])
PRIMO = 2**61 - 1
P = [(1 - X) ** 2, -(1 - 3 * X + 3 * X**2), X**2]          # P(x, A) = somma di P[i](x) * A^i
DUE = fmpq_mpoly_ctx.get(("x", "A"), "lex")                # polinomi in x e A


def in_due(c):
    """Il polinomio c[0](x) + c[1](x)*A + c[2](x)*A^2 + ..."""
    return DUE.from_dict({(j, i): v for i, q in enumerate(c) for j, v in enumerate(q.coeffs()) if v})


def ordine(f):
    """Grado del primo termine non nullo."""
    return next(i for i in range(f.degree() + 1) if f[i] != 0)


def radice_vicina(p, a, N):
    """Lemma di Hensel: se P(x, a) comincia dal grado N e la derivata di P in a comincia dal grado s, con N > 2s, allora
    P ha una e una sola radice che coincide con a fino al grado N-s-1. Restituisce N-s, o None se non torna."""
    v, dv = fmpq_poly([]), fmpq_poly([])
    for c in reversed(p):
        dv = (dv * a + v).truncate(N)
        v = (v * a + c).truncate(N)
    if v.degree() >= 0 or dv.degree() < 0 or N <= 2 * ordine(dv):
        return None
    return N - ordine(dv)


def scrivi(f, potenze, N, massimo):
    """Cerca q*F = somma di c_i*A^i con polinomi di grado <= D, D il piu' piccolo possibile. Prima prova modulo un numero
    primo, che e' veloce, poi calcola il nucleo con gli interi solo per il D giusto. Restituisce [q, c_0, c_1, ...] e D."""
    serie = [[int(s[i]) for i in range(N)] for s in [f] + potenze]
    for D in range(massimo + 1):
        larghezza = len(serie) * (D + 1)
        if N <= larghezza + 20:
            break
        m = fmpz_mat(N, larghezza, [s[i - j] if i >= j else 0 for i in range(N) for s in serie for j in range(D + 1)])
        if nmod_mat(m, PRIMO).rank() == larghezza:
            continue
        nucleo, quanti = m.nullspace()
        if quanti:
            q, *c = (fmpq_poly([nucleo[i + j, 0] for j in range(D + 1)]) for i in range(0, larghezza, D + 1))
            if q.degree() >= 0:
                return [q] + [-y for y in c], D
    return None, None


def certifica(stati, regole, p, N, massimo=14):
    """Controlla che gli alberi accettati dall'automa abbiano la serie A con P(x, A) = 0. Restituisce (frase, esito)."""
    F = {t: [int(t == 0)] + [0] * (N - 1) for t in stati}
    for n in range(1, N):
        for (a, b), t in regole.items():
            F[t][n] += sum(F[a][i] * F[b][n - 1 - i] for i in range(n))
    F = {t: fmpq_poly(f) for t, f in F.items()}
    a = sum(F.values(), fmpq_poly([]))
    sicuri = radice_vicina(p, a, N)               # A = la radice di P che coincide con il conteggio fino a qui
    if sicuri is None:
        return "l'equazione non torna gia' sui primi termini", False
    potenze = [UNO]
    for _ in range(len(p) - 2):
        potenze.append((potenze[-1] * a).truncate(N))
    G, grado, den = {}, 0, UNO
    for t in stati:
        G[t], D = scrivi(F[t], potenze, N, massimo)
        if G[t] is None:
            return f"lo stato {t} non si scrive con A", False
        grado = max(grado, D)
        den = den * G[t][0] // den.gcd(G[t][0])
    # F_t = num[t] / den; un'uguaglianza tra polinomi in x e A vale modulo P se la differenza e' un multiplo di P
    num = {t: in_due([y * (den // q) for y in c]) for t, (q, *c) in G.items()}
    den, modulo, (x, A) = in_due([den]), in_due(p), DUE.gens()
    # 1. il sistema
    destra = dict.fromkeys(stati, DUE.constant(0))
    for (s, d), t in regole.items():
        destra[t] = destra[t] + num[s] * num[d]
    sistema = num[0] == den and all((den * num[t] - x * destra[t]) % modulo == 0 for t in stati if t)
    # 2. i candidati sono serie di potenze: q*F_t = somma di c_i*A^i nei gradi sicuri, e q comincia da un grado piu' piccolo
    potenza = True
    for t, (q, *c) in G.items():
        diff = q * F[t]
        for y, pot in zip(c, potenze):
            diff = diff - y * pot
        potenza = potenza and diff.truncate(sicuri).degree() < 0 and ordine(q) < sicuri
    # 3. la somma
    totale = (sum(num.values()) - den * A) % modulo == 0
    ok = sistema and potenza and totale
    return f"{len(stati)} stati, polinomi fino al grado {grado}: " + ("vale per ogni n" if ok else
           f"NON TORNA (sistema {sistema}, serie {potenza}, somma {totale})"), ok


if __name__ == "__main__":
    tutto = True
    for testo in MOTIVI:
        frase, ok = certifica(*automa(leggi(testo)), P, 110)
        tutto = tutto and ok
        print(testo, frase, flush=True)
    print("ESITO:", "tutto torna" if tutto else "NON TORNA")
    sys.exit(not tutto)
