# Verifiche su A365510 (23 e 24/12/2026)

I termini pubblicati vengono dalla voce OEIS, la definizione dall'articolo (arXiv:2306.08420, Sezione 2.2). Dove la tabella dice «no», la formula serve solo per il confronto.

**Tutto torna: la formula è giusta per ogni n e sono giusti anche i termini nuovi.** C'è anche una verifica formale, in Lean.

| Script | Cosa fa | Fin dove | Usa la formula? | Esito |
|---|---|---|---|---|
| `a_formula.py` | Calcola la formula in quattro modi: sistema, forma chiusa, ricorrenza, somma con A004148 | n = 0..1000 | sì | Uguali tra loro e ai 14 termini pubblicati |
| `b_definizione.py` | Prova la definizione alla lettera: tutti i modi di mettere i 5 nodi del motivo nell'albero | n = 1..8, gli altri cinque motivi della voce n = 1..7 | no | Uguale |
| `c_conteggio_diretto.py` (usa `ContaAlberi.java`) | Costruisce tutti gli alberi uno per uno e conta quelli senza il motivo | n = 1..18 (con 18 nodi 477.638.700 alberi), gli altri cinque motivi n = 1..14 | no | Uguale |
| `d_automa.py` | Conta con un automa costruito dal motivo | n = 0..60 | no | Uguale, per tutti e sei i motivi |
| `g_ogni_n.py` | Parte dall'automa e dimostra con algebra esatta che la serie è quella della formula | **ogni n** | sì, è la cosa da dimostrare | Vale per tutti e sei i motivi |
| `A365510.lean` | Dimostra in Lean la formula, dalla definizione dell'articolo presa alla lettera | **ogni n**, solo il motivo del titolo | sì, è la cosa da dimostrare | Dimostrata. Dimostrati anche i primi 28 termini |
| `e_bfile.py` | Crea `b365510.txt` (con `python e_bfile.py scrivi`) e lo rilegge dal disco | n = 1..1000 | sì | Formato giusto, numeri uguali a un secondo calcolo |
| `a365510.gp` (nella cartella sopra) | Il programma PARI, provato su due pagine web (PARI 2.19.1 e 2.17.3) e su un PC (2.15.4) | n = 1..1000, sul PC n = 1..10000 | sì | Stessi 1000 termini del b-file; fino a 10000 uguale alla ricorrenza |

In più, fatti da altri agenti AI con l'istruzione di non aprire questi script (conoscevano però già la formula):

- un secondo conteggio di tutti gli alberi fino a 16 nodi, con un altro programma: stessi numeri;
- una seconda dimostrazione, partendo solo dalla definizione: stesse equazioni;
- due revisioni della dimostrazione, l'ultima sul testo di `dimostrazione.md`: nessun errore nel ragionamento; i perché che mancavano sono stati aggiunti.

## Le formule controllate

La serie A parte da n = 0 (albero vuoto), la voce OEIS da n = 1.

- Forma chiusa: A = (1-3x+3x² - √((1-5x+5x²)(1-x+x²)))/(2x²).
- Ricorrenza: (n+2)a(n) = 3(2n+1)a(n-1) - 11(n-1)a(n-2) + 5(2n-5)a(n-3) - 5(n-4)a(n-4) per n > 4.
- Somma: a(n) = somma per k=1..n di binomiale(n-1,k-1)·A004148(k).

La somma è dimostrata in fondo a `dimostrazione.md`. La ricorrenza segue dalla forma chiusa. Sia R la radice e P il polinomio sotto la radice: da R² = P viene 2·P·R' = P'·R, che è una ricorrenza per i coefficienti r(n) di R, e a(n) = -r(n+2)/2 per n ≥ 1.

## Cosa non dicono

- `A365510.lean`: Lean garantisce i passaggi, non che si stia parlando degli alberi giusti. Per quello bisogna leggere le definizioni e gli enunciati (parti 1 e 5 del file, e `terms` in fondo). A favore: i primi 14 termini che ne escono sono quelli già pubblicati nella voce.
- `g_ogni_n.py` è una dimostrazione al calcolatore, non una verifica formale: si fida dell'automa (controllato con (b) e (c)) e della libreria python-flint. Con un'equazione sbagliata risponde di no: provato con nove, quattro delle quali sbagliate solo dopo i termini che usa.
- PARI è stato provato fino a 10000 termini. Con la memoria di base (8 MB) si ferma tra 2500 e 3000.

## La prova in Lean

- Usa solo i tre assiomi standard di Lean, senza passaggi lasciati in sospeso («sorry»). La accetta anche `leanchecker`, che fa ripassare il file compilato allo stesso nucleo di Lean: non è un verificatore indipendente.
- I passaggi sono quelli di `dimostrazione.md`, con le stesse equazioni (I), (II) e (III).
- Due agenti AI hanno confrontato le definizioni con quelle dell'articolo e non hanno trovato differenze. Uno l'ha fatto anche a macchina, provando tutte le funzioni dai nodi del motivo a quelli dell'albero: motivi fino a 4 nodi in alberi fino a 5, e il motivo del titolo in alberi fino a 6. Il confronto l'hanno fatto solo agenti AI.
- Cinque versioni guastate apposta (un segno sotto la radice, un coefficiente al numeratore, un termine sbagliato di uno, due motivi diversi) sono state tutte rifiutate.

L'uscita è in `esiti/h_lean.txt`.

## Per rifarli

Da questa cartella, con Python 3 (provati con la 3.12; serve `python-flint`, provato con la 0.9.0, solo per `g_ogni_n.py`) e Java 17:

    python a_formula.py
    python b_definizione.py
    python c_conteggio_diretto.py
    python d_automa.py
    python e_bfile.py
    python g_ogni_n.py

Ognuno dura meno di un minuto e finisce con una riga che comincia con `ESITO`. Le uscite di questa volta sono nella cartella `esiti`.

Per Lean, da una copia di Mathlib al commit `0df444a360eaa60ab8c11dca51a86af692955474` (Lean 4.33.1):

    lake exe cache get
    lake env lean percorso/di/A365510.lean

Va bene se escono solo tre righe con «depends on axioms», ognuna con `[propext, Classical.choice, Quot.sound]` e nient'altro. Dura meno di mezzo minuto.

Per PARI: aprire https://sagecell.sagemath.org, scegliere «GP», incollare la riga di `a365510.gp`, scrivere `seq(28)` nella riga sotto e premere «Evaluate».
