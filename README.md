# OEIS A365510: binary trees that avoid 0((00)[0(00)])

Maurizio Falconi, December 2026. ORCID [0009-0005-3162-3651](https://orcid.org/0009-0005-3162-3651)

[A365510](https://oeis.org/A365510) counts the binary trees with n nodes that do not contain a certain pattern of five nodes, `0((00)[0(00)])`. The first comment of the entry explains this notation. The pattern comes from P. Gregor, T. Mütze and Namrata ([arXiv:2306.08420](https://arxiv.org/abs/2306.08420)). In their notation it is (13245, 1101), which their Table 3 lists under 13245 as 1-0-. In December 2026 the entry had 14 terms and no formula. This repository contains a proof of the generating function, its formal verification in Lean, the first 1000 terms and the programs that check them.

## The formula

    Sum_{n>=1} a(n)*x^n = (1 - 3*x + x^2 - sqrt((1 - 5*x + 5*x^2)*(1 - x + x^2)))/(2*x^2)

The formula is not new: it follows from two other texts put together.

- T. Mansour and M. Shattuck, [On ascent sequences avoiding 021 and a pattern of length four](https://ajc.maths.uq.edu.au/download/96/ajc_v96_p049.pdf), Australas. J. Combin. 96 (2026), 49-80. Theorem 2.7 gives the same series, plus the term 1, for certain ascent sequences. The authors note that it agrees with A365510 for n = 1..11 and suggest looking for a bijection.
- Z. He, [From 021-avoiding ascent sequences to binary trees and Catalan words](https://github.com/eli3360593302-hue/published-preprints/tree/main/papers/wrs-p010980/v1.0), 20 December 2026, not peer reviewed. It gives a bijection between those sequences and these trees, based on the same criterion as step 1 below.

The proof below is direct: it starts from the trees and uses neither of them.

## The proof

The five nodes of the pattern are r, c, s, d, e:

    r
     \
      c
     / .
    s   .
         d
          \
           e

A tree contains the pattern if it has five different nodes placed like this: c is the right child of r, s is the left child of c, e is the right child of d (contiguous edges), and d is any node of the right subtree of c (non-contiguous edge). Where the pattern has no child, the tree may have one. A right edge joins a node to its right child.

**1. One node is enough.** Call a node *bad* if it is a right child, has a left child, and there is at least one right edge inside its right subtree. The edge from the node to its own right child does not count, because it is not inside that subtree.

A tree contains the pattern if and only if it has a bad node. If the tree contains the pattern, the node in the place of c is bad. If c is a bad node, take its parent as r, its left child as s, and the two ends of a right edge inside its right subtree as d and e: the five nodes are different.

**2. Cut at the root.** Let A be the generating function of the trees with no bad node, and G that of the trees that still have no bad node when they are attached to the right of a node. Both include the empty tree. Whether a node is bad depends only on what is below it and on whether it is a right child.

The root of a tree is not a right child, and neither is the root of its left subtree. So a nonempty tree has no bad node if and only if its left subtree is counted by A and its right subtree by G:

    A = 1 + x*A*G                                   (I)

Now attach a nonempty tree to the right of a node: its root c is a right child. If the left subtree of c is empty, c is not bad, and the right subtree only has to be counted by G. If the left subtree is not empty, which gives A - 1, the right subtree must have no right edge. Then it is a path of left children, and there is one such path for each number of nodes, 0 included. No node in it is bad, so

    G = 1 + x*G + x*(A - 1)/(1 - x)                 (II)

**3. Solve.** Eliminating G gives

    x^2*A^2 - (1 - 3*x + 3*x^2)*A + (1 - x)^2 = 0   (III)

with discriminant (1 - 3x + 3x^2)^2 - 4x^2(1 - x)^2 = (1 - 5x + 5x^2)(1 - x + x^2). Since 2x^2 A has no constant term, the sign of the square root is minus. The entry starts from n = 1, so its generating function is A - 1, which is the formula above.

`dimostrazione.md` has a longer version, in Italian, and the proof of a second formula: a(n) = Sum_{k=1..n} binomial(n-1,k-1)*[A004148](https://oeis.org/A004148)(k). An equivalent sum, found by a program and without proof, has been in [LODA](https://github.com/loda-lang/loda-programs/blob/main/oeis/365/A365510.asm) since October 2023.

## The proof in Lean

`verifica/A365510.lean` proves the formula for every n in Lean 4 with Mathlib. It starts from the definition of containment in Section 2.2 of [arXiv:2306.08420](https://arxiv.org/abs/2306.08420) and follows the three steps above, with the same equations. It also proves the values of a(1), ..., a(28). It contains no `sorry` and uses only the three standard axioms of Lean.

Lean guarantees the steps, not that the definitions are about the right trees. For that, read `IsVertex`, `Contains`, `pattern`, `contiguous` and `a` in part 1 of the file, `series` in part 5, and the statements `root` (the square root exists and is unique), `formula` and `terms`.

To check it, from a copy of Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474` (Lean 4.33.1):

    lake exe cache get
    lake env lean path/to/A365510.lean

It must print three lines, one for each statement, that end with `depends on axioms: [propext, Classical.choice, Quot.sound]`, and nothing else.

## Contents

- `dimostrazione.md`: the proof, in Italian
- `a365510.gp`: a PARI program; after loading it, `seq(28)` returns the first 28 terms
- `b365510.txt`: a(n) for n = 1..1000
- `verifica/`: the checks. The comments are in Italian, except in the Lean file. `ESITO.md` describes the checks and `esiti/` has their output

## Checks

| Program | What it does | Range |
|---|---|---|
| `A365510.lean` | proves the formula from the definition | every n |
| `g_ogni_n.py` | proves the formula with exact algebra, from an automaton built from the pattern | every n |
| `d_automa.py` | counts the trees with that automaton, with no formula | n = 0..60 |
| `c_conteggio_diretto.py` | builds every tree and counts those without the pattern, with no formula | n = 1..18 |
| `b_definizione.py` | tries every way to place the five nodes in every tree, with no formula, and checks step 1 tree by tree | n = 1..8 |
| `a_formula.py` | computes the formula in four ways | n = 0..1000 |
| `e_bfile.py` | checks `b365510.txt` against equations (I) and (II) | n = 1..1000 |

`g_ogni_n.py`, `d_automa.py`, `c_conteggio_diretto.py` and `b_definizione.py` also check the other five patterns that the entry lists with the same numbers, the last two on smaller ranges.

To run them, from the folder `verifica`, with Python 3 (tested with 3.12):

    python a_formula.py

With no argument each program covers the range in the table. `g_ogni_n.py` also needs `python-flint` (tested with 0.9.0), and `c_conteggio_diretto.py` needs a JDK (tested with Java 17). Each program takes less than a minute, ends with a line that starts with `ESITO`, and has exit code 0 if everything agrees.

## Use of AI

This work was done with the AI system Claude (Anthropic) under my direction. Claude checked the formula, searched the literature, computed the terms and wrote the programs, the proof, its Lean verification and this page. The proof has not been peer reviewed.
