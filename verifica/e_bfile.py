"""Controllo (e): crea ../b365510.txt e lo ricontrolla rileggendolo dal disco, riga per riga.

Formato chiesto da OEIS (https://oeis.org/SubmitB.html): righe "n a(n)" con uno spazio in mezzo, solo ASCII, una riga
vuota in fondo.

I numeri scritti vengono dalla ricorrenza di a_formula.py. Quelli riletti si confrontano uno per uno con il sistema della
dimostrazione (un calcolo diverso) e con i 14 termini pubblicati. Alla fine stampa un'impronta, cioe' un numero solo che
dipende da tutti i termini: il programma PARI deve dare la stessa (vedi esiti/f_pari.txt).

Uso: python e_bfile.py scrivi     crea il file e lo controlla
     python e_bfile.py            controlla il file che c'e'
"""
import re
import sys
from pathlib import Path

from a_formula import ricorrenza, sistema
from motivi import PUBBLICATI

FILE = Path(__file__).resolve().parent.parent / "b365510.txt"
N = 1000


def scrivi():
    FILE.write_bytes("".join(f"{n} {a}\n" for n, a in enumerate(ricorrenza(N)) if n).encode("ascii") + b"\n")


def impronta(valori):
    h = 0
    for v in valori:
        h = (h * 1000003 + v) % (2**127 - 1)
    return h


def controlla():
    """Rilegge il file e restituisce (termini, elenco dei problemi)."""
    grezzo, problemi = FILE.read_bytes(), []
    if not grezzo.endswith(b"\n\n") or grezzo.endswith(b"\n\n\n"):
        problemi.append("in fondo non c'e' una riga vuota sola")
    righe = grezzo.rstrip(b"\n").split(b"\n")
    storte = [r for r in righe if not re.fullmatch(rb"[1-9]\d* [1-9]\d*", r)]
    if storte:
        return [], problemi + [f"righe scritte male: {storte[:3]}"]
    coppie = [tuple(map(int, r.split())) for r in righe]
    if [n for n, _ in coppie] != list(range(1, N + 1)):
        problemi.append(f"gli n non sono 1..{N} in ordine")
    for nome, attesi in (("sistema", sistema(N)[1:]), ("pubblicati", PUBBLICATI)):
        confronto = list(zip(coppie, attesi))
        diversi = [n for (n, v), w in confronto if v != w]
        print(f"{nome:10}: {len(confronto)} righe confrontate,", f"DIVERSE per n = {diversi[:5]}" if diversi else "tutte uguali")
        if diversi:
            problemi.append(f"non torna: {nome}")
    return [v for _, v in coppie], problemi


if __name__ == "__main__":
    if sys.argv[1:] == ["scrivi"]:
        scrivi()
    elif sys.argv[1:]:
        sys.exit("ESITO: argomento sconosciuto, l'unico e' scrivi")
    termini, problemi = controlla()
    if not problemi:
        print(f"{FILE.name}: {len(termini)} righe, {FILE.stat().st_size} byte, a({N}) ha {len(str(termini[-1]))} cifre, "
              f"comincia con {str(termini[-1])[:12]} e finisce con {str(termini[-1])[-6:]}")
        for quanti in (30, 100, N):
            print(f"impronta dei primi {quanti:4} termini: {impronta(termini[:quanti])}")
        data = ", ".join(map(str, termini))[:261].rpartition(",")[0]     # i termini interi che stanno in 260 caratteri
        print(f"campo DATA ({data.count(',') + 1} termini, {len(data)} caratteri): {data}")
    print("ESITO:", "il file va bene" if not problemi else f"NON VA BENE: {problemi}")
    sys.exit(bool(problemi))
