"""I motivi di A365510, scritti come nella voce OEIS, e i termini pubblicati. Lo usano tutti i controlli.

Notazione (primo commento della voce): 0 = niente, (SD) = nodo attaccato al padre con un arco stretto (il figlio deve essere
proprio il figlio), [SD] = nodo attaccato con un arco largo (basta un discendente dallo stesso lato), SD = la radice.
"""
import sys

# campo DATA letto il 23/12/2026: a(1), a(2), ...
PUBBLICATI = [1, 2, 5, 14, 41, 123, 376, 1168, 3678, 11716, 37688, 122261, 399533, 1314023]
# il primo e' quello del titolo; gli altri, nel secondo commento, danno gli stessi numeri
MOTIVI = ["0((00)[0(00)])", "0((00)[(00)0])", "0((0[0(00)])0)", "0((0[(00)0])0)", "(00)(0[0(00)])", "(00)(0[(00)0])"]


def leggi_n(predefinito):
    """N dalla riga di comando. Con meno di 7 nodi anche dei motivi sbagliati darebbero «tutto torna»: quelli con altri
    numeri si riconoscono tutti solo da 7."""
    N = int(sys.argv[1]) if len(sys.argv) > 1 else predefinito
    if N < 7:
        sys.exit("ESITO: non provato, N deve essere almeno 7")
    return N


def leggi(testo):
    """Restituisce la lista dei nodi in preordine: (figlio sinistro, figlio destro, arco verso il padre stretto?)."""
    nodi, pos = [], 0

    def pezzo():
        nonlocal pos
        c = testo[pos]
        pos += 1
        if c == "0":
            return None
        assert c in "([", f"carattere inatteso {c!r} in {testo}"
        i = nodo(c == "(")
        assert testo[pos] == {"(": ")", "[": "]"}[c], f"parentesi sbagliate in {testo}"
        pos += 1
        return i

    def nodo(stretto):
        i = len(nodi)
        nodi.append(None)
        s = pezzo()
        d = pezzo()
        nodi[i] = (s, d, stretto)
        return i

    nodo(True)
    assert pos == len(testo), f"resta del testo in {testo}"
    return nodi
