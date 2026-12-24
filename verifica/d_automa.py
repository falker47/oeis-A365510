"""Controllo (d): conteggio con un automa costruito dal motivo, senza le formule.

Per ogni nodo del motivo diverso dalla radice basta sapere, di un albero T, una cosa sola:
    arco stretto: il pezzo di motivo che parte da quel nodo si puo' mettere con la sua cima sulla radice di T?
    arco largo:   si puo' mettere da qualche parte in T?
L'elenco delle risposte e' lo stato di T. Lo stato di un albero si ricava da quelli dei due sottoalberi, e anche se il
motivo intero compare con la cima sulla radice. Quindi per contare gli alberi che lo evitano basta tenere, per ogni n,
quanti alberi ci sono in ciascuno stato. I motivi arrivano dalla notazione OEIS, le regole dalla definizione
dell'articolo: delle formule qui non c'e' niente, servono solo per il confronto.

La stessa idea, per un motivo misto qualunque, e' in Z. He, «Mixed binary-tree patterns: finite states, algebraic series
and an involution», 30/11/2026, non rivisto da altri studiosi. Li' lo stato tiene tutte e due le risposte per ogni nodo:
https://github.com/eli3360593302-hue/published-preprints/tree/main/papers/g2-1275/v1.0

Uso: python d_automa.py [N]     (60 se manca)
"""
import sys

from a_formula import sistema
from motivi import MOTIVI, leggi, leggi_n


def automa(motivo):
    """Stati raggiungibili dagli alberi che evitano il motivo e transizioni: (stato sinistro, stato destro) -> stato.
    Uno stato e' un insieme di nodi del motivo, scritto come numero in binario; 0 e' quello dell'albero vuoto."""
    k = len(motivo)

    def unisci(s, d):
        """Stato della radice con sottoalberi negli stati s e d; None se il motivo intero compare li'."""
        cima = [all(q is None or lato >> q & 1 for q, lato in ((motivo[p][0], s), (motivo[p][1], d))) for p in range(k)]
        if cima[0]:
            return None
        return sum(1 << p for p in range(1, k) if cima[p] or (not motivo[p][2] and (s | d) >> p & 1))

    stati = {0}
    while True:
        regole = {(s, d): t for s in stati for d in stati if (t := unisci(s, d)) is not None}
        if stati.issuperset(regole.values()):
            return stati, regole
        stati.update(regole.values())


def conta(motivo, N):
    stati, regole = automa(motivo)
    per_stato = {t: [int(t == 0)] + [0] * N for t in stati}
    for n in range(1, N + 1):
        for (s, d), t in regole.items():
            per_stato[t][n] += sum(per_stato[s][i] * per_stato[d][n - 1 - i] for i in range(n))
    return [sum(v) for v in zip(*per_stato.values())], len(stati)


if __name__ == "__main__":
    N = leggi_n(60)
    atteso = sistema(N)
    ok = True
    for testo in MOTIVI:
        c, stati = conta(leggi(testo), N)
        diversi = [n for n in range(N + 1) if c[n] != atteso[n]]
        ok = ok and not diversi
        print(f"{testo} {stati} stati, n = 0..{N}:", f"DIVERSO per n = {diversi[:5]}" if diversi else "uguale alla formula")
    print("ESITO:", "tutto torna" if ok else "NON TORNA")
    sys.exit(not ok)
