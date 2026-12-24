"""Controllo (c): scorre tutti gli alberi binari e conta quelli che evitano il motivo. Lo fa ContaAlberi.java.

Non usa formule: servono solo per il confronto. Il numero degli alberi scorsi si confronta con i numeri di Catalan,
cosi' si vede che non ne manca nessuno.

Uso: python c_conteggio_diretto.py [N]     (18 se manca: una quindicina di secondi; ogni nodo in piu' quadruplica il tempo)
     Il motivo del titolo va fino a N, gli altri cinque fino a 14.
"""
import subprocess
import sys
import tempfile
from math import comb
from pathlib import Path

from a_formula import sistema
from motivi import MOTIVI, leggi_n

qui = Path(__file__).resolve().parent


def lancia(classi, n, motivi):
    r = subprocess.run(["java", "-cp", classi, "ContaAlberi", str(n), *motivi], capture_output=True, text=True)
    if r.returncode:
        sys.exit(r.stderr)
    alberi, *conti, ms = map(int, r.stdout.split())
    return alberi, conti, ms


if __name__ == "__main__":
    N = leggi_n(18)
    attesi = sistema(N)
    ok = True
    with tempfile.TemporaryDirectory() as classi:
        subprocess.run(["javac", "-d", classi, str(qui / "ContaAlberi.java")], check=True)
        print(" n       alberi  senza il motivo  motivi provati")
        for n in range(1, N + 1):
            motivi = MOTIVI if n <= 14 else MOTIVI[:1]
            alberi, conti, ms = lancia(classi, n, motivi)
            diversi = [m for m, c in zip(motivi, conti) if c != attesi[n]]
            if alberi != comb(2 * n, n) // (n + 1):
                diversi.append("numero degli alberi")
            print(f"{n:2} {alberi:12} {conti[0]:16} {len(motivi):15} ", f"DIVERSI: {diversi}" if diversi else "ok",
                  f" {ms / 1000:.1f} s", flush=True)
            ok = ok and not diversi
    print("ESITO:", f"uguali alla formula per n = 1..{N}" if ok else "NON TORNA")
    sys.exit(not ok)
