# A365510: dimostrazione della formula

Per n >= 1, a(n) è il numero di alberi binari con n nodi che non contengono il motivo `0((00)[0(00)])`. La formula è

    Sum_{n>=1} a(n)*x^n = (1 - 3*x + x^2 - sqrt((1 - 5*x + 5*x^2)*(1 - x + x^2)))/(2*x^2).

Nella dimostrazione si conta anche l'albero vuoto: `A = 1 + Sum_{n>=1} a(n)*x^n`. Per A la formula è la stessa, con `1 - 3*x + 3*x^2` al posto di `1 - 3*x + x^2`.

## Convenzioni

In un albero binario ogni nodo ha un figlio sinistro, uno destro, tutti e due o nessuno. Un figlio solo a sinistra e un figlio solo a destra danno alberi diversi. Il sottoalbero destro di un nodo è formato dal figlio destro e da tutto quello che gli sta sotto; se il figlio non c'è, è vuoto. Lo stesso a sinistra. Un arco destro unisce un nodo al suo figlio destro.

Nel motivo 0 è l'albero vuoto e LR è un nodo con sottoalbero sinistro L e destro R; le parentesi intorno a un sottoalbero dicono che tipo di arco lo unisce al padre. Quindi i nodi sono cinque:

    r
     \
      c
     / .
    s   .
         d
          \
           e

- `c` è figlio destro di `r`, `s` è figlio sinistro di `c`, `e` è figlio destro di `d`. Sono gli archi tra parentesi tonde («contiguous»).
- `d` sta in un punto qualsiasi del sottoalbero destro di `c`. È l'arco tra parentesi quadre («non-contiguous»).

Un albero contiene il motivo se ha cinque nodi diversi messi così. Dove il motivo non ha un figlio, l'albero può averlo.

## 1. Il motivo si riconosce da un nodo solo

Chiamo **cattivo** un nodo che ha tutte e tre queste proprietà:

1. è il figlio destro di suo padre;
2. ha un figlio sinistro;
3. nel suo sottoalbero destro c'è almeno un arco destro.

**Un albero contiene il motivo se e solo se ha un nodo cattivo.**

Se contiene il motivo, il nodo al posto di `c` è cattivo: la 1 viene da `r`, la 2 da `s`, la 3 dall'arco tra `d` ed `e`, che stanno tutti e due nel sottoalbero destro di `c`.

Se `c` è un nodo cattivo, prendo come `r` suo padre, come `s` il suo figlio sinistro, come `d` ed `e` gli estremi di un arco destro nel suo sottoalbero destro. I cinque nodi sono diversi: `r` sta sopra `c`, `s` nel sottoalbero sinistro, `d` ed `e` in quello destro, con `e` figlio di `d`.

L'arco da `c` al suo figlio destro non basta per la 3, perché non sta dentro il sottoalbero.

## 2. Tagliare alla cima

Chiamo A la serie degli alberi senza nodi cattivi e G la serie degli alberi che restano senza nodi cattivi quando si appendono a destra di un nodo. In tutte e due c'è anche l'albero vuoto.

Che un nodo sia cattivo o no dipende solo da che figlio è, destro o sinistro, e da che cosa ha sotto. Sia T un albero non vuoto, con sottoalberi S a sinistra e D a destra della cima.

- La cima di T non ha padre e quella di S è un figlio sinistro: non sono mai cattive.
- La cima di D è un figlio destro, come quando D si appende a destra di un nodo.
- Per tutti gli altri nodi non cambia niente se si staccano S e D.

Quindi T non ha nodi cattivi se e solo se S è contato da A e D da G. I due si scelgono in modo indipendente e i nodi di T sono 1 più quelli di S e di D:

    A = 1 + x*A*G.                                  (I)

## 3. Contare G

Un albero non vuoto appeso a destra di un nodo ha una cima `c` con la proprietà 1. Siano S e D i suoi due sottoalberi. Come sopra, dentro S non ci sono nodi cattivi se e solo se S è contato da A, e dentro D se e solo se D è contato da G. Resta da guardare `c`.

- **S è vuoto.** `c` non ha la 2, quindi non è cattivo. Basta che D sia contato da G: `x*G`.
- **S non è vuoto.** `c` ha la 1 e la 2, quindi D non deve avere archi destri. Un albero senza archi destri è una fila di figli sinistri («left path»), e ce n'è uno per ogni numero di nodi: la serie è `1 + x + x^2 + ... = 1/(1-x)`. È sempre contato da G, perché nessun suo nodo può avere la 3. In tutto `x*(A-1)/(1-x)`.

Con l'albero vuoto

    G = 1 + x*G + x*(A-1)/(1-x).                    (II)

## 4. Risolvere

Nella (II) porto `x*G` a sinistra e moltiplico per `1-x`: `(1-x)^2*G = 1 - 2*x + x*A`. Poi moltiplico la (I) per `(1-x)^2` e sostituisco:

    (1-x)^2*A = (1-x)^2 + x*A*(1 - 2*x + x*A)

cioè

    x^2*A^2 - (1 - 3*x + 3*x^2)*A + (1-x)^2 = 0.    (III)

Il discriminante è una differenza di quadrati:

    (1 - 3*x + 3*x^2)^2 - (2*x*(1-x))^2 = (1 - 5*x + 5*x^2)*(1 - x + x^2).

## 5. Scegliere il segno

Sia R la serie che comincia con 1 e ha per quadrato il discriminante. La (III) dice che

    (2*x^2*A - (1 - 3*x + 3*x^2))^2 = R^2

e due serie con lo stesso quadrato sono uguali o opposte. Quindi `2*x^2*A` è `1 - 3*x + 3*x^2 + R` oppure `1 - 3*x + 3*x^2 - R`. Il primo membro non ha termine noto; a destra il termine noto è 2 con il più e 0 con il meno. Vale il meno:

    A = (1 - 3*x + 3*x^2 - R)/(2*x^2).

Togliendo 1, l'albero vuoto, si ha la formula dell'inizio.

## La somma con A004148

È una seconda formula: per n >= 1

    a(n) = Sum_{k=1..n} binomial(n-1,k-1)*A004148(k).

Sia `y = x/(1-x)`. Divido la (III) per `(1-x)^2`. Poiché `(1 - 3*x + 3*x^2)/(1-x)^2 = 1 - y + y^2`, resta

    y^2*A^2 - (1 - y + y^2)*A + 1 = 0.

Il titolo di A004148 è la ricorrenza `b(n+1) = b(n) + Sum_{k=1..n-1} b(k)*b(n-1-k)`. Con b(0) = 1 dice che la serie S(y) dei b(n) soddisfa `S = 1 + y*S + y^2*S*(S-1)`, che è la stessa equazione. Poiché y comincia con x, scritta così determina uno dopo l'altro anche i coefficienti in x: la soluzione è una sola e `A(x) = S(x/(1-x))`. Il coefficiente di x^n in `(x/(1-x))^k` è `binomial(n-1,k-1)`, e si ha la somma.

Una somma equivalente, trovata da un programma e senza dimostrazione, è nel progetto LODA da ottobre 2023: https://github.com/loda-lang/loda-programs/blob/main/oeis/365/A365510.asm

## Controlli

| n | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|---|
| a(n) | 1 | 1 | 2 | 5 | 14 | 41 | 123 | 376 | 1168 |
| g(n), coefficienti di G | 1 | 1 | 2 | 5 | 13 | 35 | 98 | 284 | 846 |

Con 5 nodi contiene il motivo un albero solo, quello con la forma del motivo: 42 - 1 = 41. Con 6 nodi sono 9: 132 - 9 = 123.

Fino a n = 18 i valori di a(n) coincidono con il conteggio di tutti gli alberi, uno per uno. Le parti da 1 a 5 sono state controllate anche da Lean, per ogni n: `verifica/A365510.lean`. Il resto è in `verifica/ESITO.md`.

## Riferimenti

- P. Gregor, T. Mütze, Namrata, Combinatorial generation via permutation languages. VI. Binary trees, https://arxiv.org/abs/2306.08420. La definizione dei motivi è nella Sezione 2.2; la notazione con le parentesi è nel primo commento della voce.
- T. Mansour, M. Shattuck, On ascent sequences avoiding 021 and a pattern of length four, Australas. J. Combin. 96 (2026), 49-80, https://ajc.maths.uq.edu.au/download/96/ajc_v96_p049.pdf. Il Teorema 2.7 è la stessa formula per altri oggetti. Gli autori notano che i numeri coincidono con questa voce per n <= 11 e propongono di cercare una corrispondenza.
- Z. He, From 021-avoiding ascent sequences to binary trees and Catalan words, 20/12/2026, https://github.com/eli3360593302-hue/published-preprints/tree/main/papers/wrs-p010980/v1.0. Fa corrispondere uno a uno quegli oggetti e questi alberi; nella Sezione 2 c'è lo stesso criterio della parte 1. La dimostrazione qui sopra non usa né l'uno né l'altro.
