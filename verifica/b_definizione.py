"""Controllo (b): la definizione dell'articolo presa alla lettera, su alberi piccoli.

Per ogni albero prova TUTTE le funzioni iniettive f dai nodi del motivo ai nodi dell'albero e controlla le condizioni
(i) e (ii) di arXiv:2306.08420, sezione 2.2:
    arco stretto: f(i) e' il figlio di f(padre di i) dal lato giusto;
    arco largo:   f(i) e' un discendente di f(padre di i) dal lato giusto.
Serve a mettere alla prova due cose che gli altri controlli danno per buone:
    - che la ricerca ricorsiva di ContaAlberi.java sia la stessa cosa della definizione (si confrontano i conteggi);
    - che «contiene il motivo» del titolo voglia dire: c'e' un nodo c che e' figlio destro, ha un figlio sinistro e nel
      suo sottoalbero destro ha almeno un arco destro. Questo e' il primo passo della dimostrazione, e si confronta
      albero per albero.

Uso: python b_definizione.py [N]     (8 se manca: una decina di secondi; ogni nodo in piu' moltiplica il tempo per 7)
     Il motivo del titolo va fino a N, gli altri cinque fino a 7.
"""
import sys
from functools import lru_cache
from itertools import permutations

from a_formula import sistema
from motivi import MOTIVI, leggi, leggi_n


@lru_cache(None)
def alberi(n):
    """Tutti gli alberi binari con n nodi, come coppie (sinistro, destro); None e' l'albero vuoto."""
    if n == 0:
        return (None,)
    return tuple((s, d) for k in range(n) for s in alberi(k) for d in alberi(n - 1 - k))


def tabelle(t):
    """Per ogni nodo dell'albero: figlio sinistro, figlio destro, insieme dei discendenti a sinistra e a destra."""
    figlio, sotto = [], []

    def visita(x):
        i = len(figlio)
        figlio.append([None, None])
        sotto.append([set(), set()])
        tutti = {i}
        for lato in (0, 1):
            if x[lato] is not None:
                j, dentro = visita(x[lato])
                figlio[i][lato] = j
                sotto[i][lato] = dentro
                tutti |= dentro
        return i, tutti

    visita(t)
    return figlio, sotto


def archi(motivo):
    """Gli archi del motivo: (padre, figlio, lato, stretto?)."""
    return [(p, q, lato, motivo[q][2]) for p, nodo in enumerate(motivo) for lato, q in enumerate(nodo[:2]) if q is not None]


def contiene(motivo, figlio, sotto):
    a = archi(motivo)
    return any(all(figlio[f[p]][lato] == f[q] if stretto else f[q] in sotto[f[p]][lato] for p, q, lato, stretto in a)
               for f in permutations(range(len(figlio)), len(motivo)))


def nodo_cattivo(figlio, sotto):
    """C'e' un nodo c che e' figlio destro, ha un figlio sinistro e nel sottoalbero destro ha un arco destro?"""
    destri = {d for _, d in figlio if d is not None}
    return any(figlio[c][0] is not None and any(figlio[d][1] is not None for d in sotto[c][1]) for c in destri)


if __name__ == "__main__":
    N = leggi_n(8)
    atteso = sistema(N)
    ok, quanti, lettura = True, 0, True
    for j, testo in enumerate(MOTIVI):
        m, fin = leggi(testo), N if j == 0 else 7
        conta = []
        for n in range(1, fin + 1):
            tab = [tabelle(t) for t in alberi(n)]
            si = [contiene(m, *x) for x in tab]
            conta.append(si.count(False))
            if j == 0:
                quanti += len(tab)
                lettura = lettura and si == [nodo_cattivo(*x) for x in tab]
        bene = conta == atteso[1:fin + 1]
        ok = ok and bene
        print(f"{testo} n = 1..{fin}: {conta} {'ok' if bene else 'DIVERSO'}")
    print(f"motivo del titolo letto come 'nodo cattivo': {quanti} alberi,", "sempre uguale" if lettura else "NON UGUALE")
    ok = ok and lettura
    print("ESITO:", "tutto torna" if ok else "NON TORNA")
    sys.exit(not ok)
