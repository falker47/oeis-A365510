import Mathlib.Combinatorics.Enumerative.Catalan.Tree
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# A365510: the generating function, checked by Lean for every n

To trust the result it is enough to read part 1 (what a(n) is), part 5 (the formula) and, for the terms,
the statement `terms` at the end. Parts 2, 3 and 4 are the steps of the proof in `README.md`, with the same
equations (I), (II) and (III). There is no need to read them, because Lean checks them.

Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
-/

namespace A365510

open BinaryTree Finset PowerSeries

/-! ## 1. What a(n) is

The definitions of arXiv:2306.08420, Section 2.2, taken literally. `BinaryTree Unit` is the type of binary
trees in Mathlib: `nil` is the empty tree, `S △ D` a node with left subtree S and right subtree D. -/

/-- Left or right. -/
inductive Side
  | L
  | R
  deriving DecidableEq

open Side

/-- A vertex is named by the path that leads to it from the root: `[]` is the root, `[R, L]` the left
child of its right child. The child of `i` on side `s` is `i ++ [s]`; the vertices of the subtree that
starts there are those that begin with `i ++ [s]`. -/
abbrev Vertex := List Side

/-- `i` is a vertex of the tree. -/
def IsVertex : BinaryTree Unit → Vertex → Prop
  | nil, _ => False
  | node _ _ _, [] => True
  | node _ S _, L :: i => IsVertex S i
  | node _ _ D, R :: i => IsVertex D i

/-- The tree `T` contains the pattern `(P, e)`: there is an injective map `f` from the vertices of `P` to
those of `T` such that, for every vertex `i ++ [s]` of `P` other than the root (its parent is `i`),
* (i) if `e = true` (contiguous edge), `f` sends it to the child of `f i` on the same side;
* (ii) if `e = false` (non-contiguous edge), `f` sends it into the subtree of `f i` on that side. -/
def Contains (T P : BinaryTree Unit) (e : Vertex → Bool) : Prop :=
  ∃ f : Vertex → Vertex,
    (∀ i, IsVertex P i → IsVertex T (f i)) ∧
    (∀ i j, IsVertex P i → IsVertex P j → f i = f j → i = j) ∧
    (∀ i s, IsVertex P (i ++ [s]) → e (i ++ [s]) = true → f (i ++ [s]) = f i ++ [s]) ∧
    (∀ i s, IsVertex P (i ++ [s]) → e (i ++ [s]) = false → f i ++ [s] <+: f (i ++ [s]))

/-- The five vertices of the pattern: r = `[]`, c = `[R]`, s = `[R, L]`, d = `[R, R]`, e = `[R, R, R]`. -/
def pattern : BinaryTree Unit := nil △ ((nil △ nil) △ (nil △ (nil △ nil)))

/-- All the edges are contiguous, except the one from c to d. -/
def contiguous (i : Vertex) : Bool := i ≠ [R, R]

/-- The notation of the first comment of the entry: 0 is the empty tree; a node with subtrees S and D is
(SD) if a contiguous edge joins it to its parent, [SD] if a non-contiguous one does, SD if it is the root. -/
def write (e : Vertex → Bool) : BinaryTree Unit → Vertex → String
  | nil, _ => "0"
  | node _ S D, i =>
    let t := write e S (i ++ [L]) ++ write e D (i ++ [R])
    if i = [] then t else if e i then "(" ++ t ++ ")" else "[" ++ t ++ "]"

/-- The pattern is the one in the title of the entry. -/
theorem pattern_eq_title : write contiguous pattern [] = "0((00)[0(00)])" := by decide

/-- a(n): the number of binary trees with n nodes that do not contain the pattern. -/
noncomputable def a (n : ℕ) : ℕ :=
  {T : BinaryTree Unit | T.numNodes = n ∧ ¬ Contains T pattern contiguous}.ncard

/-! ## 2. One node is enough to recognise the pattern -/

/-- There is at least one right edge. -/
def RightEdge : BinaryTree Unit → Prop
  | nil => False
  | node _ S D => D ≠ nil ∨ RightEdge S ∨ RightEdge D

/-- The root has a left child and, inside its right subtree, a right edge. -/
def BadTop : BinaryTree Unit → Prop
  | nil => False
  | node _ S D => S ≠ nil ∧ RightEdge D

/-- There is a bad node: a right child whose subtree is `BadTop`. -/
def Bad : BinaryTree Unit → Prop
  | nil => False
  | node _ S D => BadTop D ∨ Bad S ∨ Bad D

theorem rightEdge_iff (T : BinaryTree Unit) : RightEdge T ↔ ∃ i, IsVertex T (i ++ [R]) := by
  induction T with
  | nil => simp [RightEdge, IsVertex]
  | node _ S D hS hD =>
    constructor
    · rintro (h | h | h)
      · refine ⟨[], ?_⟩
        cases D with
        | nil => exact absurd rfl h
        | node => trivial
      · obtain ⟨i, hi⟩ := hS.1 h
        exact ⟨L :: i, hi⟩
      · obtain ⟨i, hi⟩ := hD.1 h
        exact ⟨R :: i, hi⟩
    · rintro ⟨_ | ⟨_ | _, i⟩, hi⟩
      · left
        rintro rfl
        exact hi
      · exact Or.inr (Or.inl (hS.2 ⟨i, hi⟩))
      · exact Or.inr (Or.inr (hD.2 ⟨i, hi⟩))

theorem bad_iff (T : BinaryTree Unit) :
    Bad T ↔ ∃ i j, IsVertex T (i ++ [R, L]) ∧ IsVertex T (i ++ R :: R :: (j ++ [R])) := by
  induction T with
  | nil => simp [Bad, IsVertex]
  | node _ S D hS hD =>
    constructor
    · rintro (h | h | h)
      · cases D with
        | nil => exact h.elim
        | node _ S' D' =>
          obtain ⟨h1, h2⟩ := h
          obtain ⟨j, hj⟩ := (rightEdge_iff D').1 h2
          refine ⟨[], j, ?_, hj⟩
          cases S' with
          | nil => exact absurd rfl h1
          | node => trivial
      · obtain ⟨i, j, h1, h2⟩ := hS.1 h
        exact ⟨L :: i, j, h1, h2⟩
      · obtain ⟨i, j, h1, h2⟩ := hD.1 h
        exact ⟨R :: i, j, h1, h2⟩
    · rintro ⟨_ | ⟨_ | _, i⟩, j, h1, h2⟩
      · left
        cases D with
        | nil => exact h1.elim
        | node _ S' D' =>
          refine ⟨?_, (rightEdge_iff D').2 ⟨j, h2⟩⟩
          rintro rfl
          exact h1
      · exact Or.inr (Or.inl (hS.2 ⟨i, j, h1, h2⟩))
      · exact Or.inr (Or.inr (hD.2 ⟨i, j, h1, h2⟩))

/-- Whatever lies above a vertex is a vertex. -/
theorem IsVertex.of_append {T : BinaryTree Unit} {i j : Vertex} (h : IsVertex T (i ++ j)) :
    IsVertex T i := by
  induction i generalizing T with
  | nil =>
    cases T with
    | nil => exact h.elim
    | node => trivial
  | cons s i ih =>
    cases T with
    | nil => exact h.elim
    | node _ S D => cases s <;> exact ih h

theorem vertex_pattern {i : Vertex} (h : IsVertex pattern i) :
    i = [] ∨ i = [R] ∨ i = [R, L] ∨ i = [R, R] ∨ i = [R, R, R] := by
  rcases i with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩⟩⟩ <;>
    simp_all [pattern, IsVertex]

theorem edge_pattern {i : Vertex} {s : Side} (h : IsVertex pattern (i ++ [s])) :
    (i = [] ∧ s = R) ∨ (i = [R] ∧ s = L) ∨ (i = [R] ∧ s = R) ∨ (i = [R, R] ∧ s = R) := by
  rcases i with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩⟩⟩ <;> cases s <;>
    simp_all [pattern, IsVertex]

/-- Where the five vertices of the pattern go, if r goes to `i` and `j` leads from the right child of c to d. -/
def place (i j : Vertex) : Vertex → Vertex
  | [] => i
  | [R] => i ++ [R]
  | [R, L] => i ++ [R, L]
  | [R, R] => i ++ R :: R :: j
  | _ => i ++ R :: R :: (j ++ [R])

theorem contains_iff_bad (T : BinaryTree Unit) : Contains T pattern contiguous ↔ Bad T := by
  rw [bad_iff]
  constructor
  · rintro ⟨f, hf, -, h1, h0⟩
    have hc : f [R] = f [] ++ [R] := h1 [] R (by simp [pattern, IsVertex]) (by decide)
    have hs : f [R, L] = f [R] ++ [L] := h1 [R] L (by simp [pattern, IsVertex]) (by decide)
    obtain ⟨j, hd⟩ : f [R] ++ [R] <+: f [R, R] := h0 [R] R (by simp [pattern, IsVertex]) (by decide)
    have he : f [R, R, R] = f [R, R] ++ [R] := h1 [R, R] R (by simp [pattern, IsVertex]) (by decide)
    refine ⟨f [], j, ?_, ?_⟩
    · have := hf [R, L] (by simp [pattern, IsVertex])
      simpa [hs, hc] using this
    · have := hf [R, R, R] (by simp [pattern, IsVertex])
      rw [he, ← hd, hc] at this
      simpa using this
  · rintro ⟨i, j, h1, h2⟩
    refine ⟨place i j, ?_, ?_, ?_, ?_⟩
    · intro k hk
      rcases vertex_pattern hk with rfl | rfl | rfl | rfl | rfl
      · exact h1.of_append
      · exact IsVertex.of_append (j := [L]) (by simpa [place] using h1)
      · exact h1
      · exact IsVertex.of_append (j := [R]) (by simpa [place] using h2)
      · exact h2
    · intro k l hk hl hkl
      rcases vertex_pattern hk with rfl | rfl | rfl | rfl | rfl <;>
        rcases vertex_pattern hl with rfl | rfl | rfl | rfl | rfl <;> simp_all [place]
    all_goals
      intro k s hk he
      rcases edge_pattern hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp_all [contiguous, place]

/-! ## 3. Equations (I) and (II), by cutting the tree at the root -/

theorem rightEdge_of_badTop {T : BinaryTree Unit} (h : BadTop T) : RightEdge T := by
  cases T with
  | nil => exact h.elim
  | node _ S D => exact Or.inr (Or.inr h.2)

theorem rightEdge_of_bad {T : BinaryTree Unit} (h : Bad T) : RightEdge T := by
  induction T with
  | nil => exact h.elim
  | node _ S D hS hD =>
    rcases h with h | h | h
    · exact Or.inr (Or.inr (rightEdge_of_badTop h))
    · exact Or.inr (Or.inl (hS h))
    · exact Or.inr (Or.inr (hD h))

open Classical in
/-- The number of trees with n nodes that have property p. -/
noncomputable def count (p : BinaryTree Unit → Prop) (n : ℕ) : ℕ := #{T ∈ treesOfNumNodesEq n | p T}

/-- The series with coefficients `count p n`. -/
noncomputable def gf (p : BinaryTree Unit → Prop) : ℚ⟦X⟧ := PowerSeries.mk fun n => (count p n : ℚ)

/-- Nonempty trees whose left subtree has property p and whose right subtree has property q. -/
def Split (p q : BinaryTree Unit → Prop) : BinaryTree Unit → Prop
  | nil => False
  | node _ S D => p S ∧ q D

theorem count_zero {p : BinaryTree Unit → Prop} (h : p nil) : count p 0 = 1 := by
  classical
  unfold count
  rw [treesOfNumNodesEq_zero, filter_singleton, if_pos h, card_singleton]

theorem count_eq_zero {p : BinaryTree Unit → Prop} {n : ℕ} (h : ∀ T, T.numNodes = n → ¬ p T) :
    count p n = 0 := by
  classical
  exact card_filter_eq_zero_iff.2 fun T hT => h T (mem_treesOfNumNodesEq.1 hT)

theorem count_split (p q : BinaryTree Unit → Prop) (n : ℕ) :
    count (Split p q) (n + 1) = ∑ ij ∈ antidiagonal n, count p ij.1 * count q ij.2 := by
  classical
  unfold count
  rw [treesOfNumNodesEq_succ, filter_biUnion, card_biUnion]
  · refine sum_congr rfl fun ij _ => ?_
    rw [filter_map, card_map, ← card_product, ← filter_product]
    exact congrArg _ (filter_congr fun _ _ => Iff.rfl)
  · intro ij _ kl _ hne
    rw [Function.onFun, disjoint_left]
    intro T h1 h2
    simp only [mem_filter, mem_map, mem_product, mem_treesOfNumNodesEq] at h1 h2
    obtain ⟨⟨⟨S, D⟩, ⟨hS, hD⟩, rfl⟩, -⟩ := h1
    obtain ⟨⟨⟨S', D'⟩, ⟨hS', hD'⟩, h⟩, -⟩ := h2
    obtain ⟨rfl, rfl⟩ : S' = S ∧ D' = D := by simpa using h
    exact hne (Prod.ext (hS.symm.trans hS') (hD.symm.trans hD'))

theorem gf_split (p q : BinaryTree Unit → Prop) : gf (Split p q) = X * (gf p * gf q) := by
  ext n
  cases n with
  | zero =>
    have : count (Split p q) 0 = 0 := count_eq_zero fun T hT => by
      cases T with
      | nil => exact id
      | node => simp at hT
    simp [gf, this]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_mul]
    simp [gf, count_split]

theorem gf_nil : gf (fun T => T = nil) = 1 := by
  ext n
  cases n with
  | zero => simp [gf, count_zero]
  | succ n =>
    have : count (fun T => T = nil) (n + 1) = 0 := count_eq_zero fun T hT h => by
      subst h
      simp at hT
    simp [gf, this, coeff_one]

theorem gf_or {p q r : BinaryTree Unit → Prop} (h : ∀ T, r T ↔ p T ∨ q T)
    (hd : ∀ T, p T → ¬ q T) : gf r = gf p + gf q := by
  classical
  ext n
  have : count r n = count p n + count q n := by
    unfold count
    rw [← card_union_of_disjoint, ← filter_or]
    · exact congrArg _ (filter_congr fun T _ => h T)
    · exact disjoint_filter.2 fun T _ => hd T
  simp [gf, this]

/-- The generating function of the trees with no bad node, including the empty one. -/
noncomputable def A : ℚ⟦X⟧ := gf fun T => ¬ Bad T

/-- The same without the empty tree: this is the series of the entry. -/
noncomputable def A₁ : ℚ⟦X⟧ := gf fun T => T ≠ nil ∧ ¬ Bad T

/-- The generating function of the trees that still have no bad node when they are attached to the right of a node. -/
noncomputable def G : ℚ⟦X⟧ := gf fun T => ¬ Bad T ∧ ¬ BadTop T

/-- The generating function of the trees with no right edge. -/
noncomputable def F : ℚ⟦X⟧ := gf fun T => ¬ RightEdge T

theorem A_eq : A = 1 + A₁ := by
  rw [← gf_nil]
  refine gf_or (fun T => ?_) fun T h h' => h'.1 h
  cases T <;> simp [Bad]

/-- Equation (I). -/
theorem eq_I : A = 1 + X * (A * G) := by
  rw [← gf_nil, A, G, ← gf_split]
  refine gf_or (fun T => ?_) ?_
  · cases T with
    | nil => simp [Bad]
    | node _ S D => simp only [Bad, Split, reduceCtorEq, false_or]; tauto
  · rintro _ rfl h
    exact h

/-- F = 1/(1-x): there is one tree with no right edge for each number of nodes. -/
theorem eq_F : F = 1 + X * (F * 1) := by
  rw [← gf_nil, F, ← gf_split]
  refine gf_or (fun T => ?_) ?_
  · cases T with
    | nil => simp [RightEdge]
    | node _ S D =>
      simp only [RightEdge, Split, reduceCtorEq, false_or, ne_eq, not_or, not_not]
      have : D = nil → ¬ RightEdge D := by
        rintro rfl h
        exact h
      tauto
  · rintro _ rfl h
    exact h

/-- Equation (II). -/
theorem eq_II : G = 1 + (X * (1 * G) + X * (A₁ * F)) := by
  rw [← gf_nil, G, A₁, F, ← gf_split, ← gf_split, ← gf_or (fun _ => Iff.rfl)]
  · refine gf_or (fun T => ?_) ?_
    · cases T with
      | nil => simp [Bad, BadTop]
      | node _ S D =>
        simp only [Bad, BadTop, Split, reduceCtorEq, false_or]
        have h1 : Bad D → RightEdge D := rightEdge_of_bad
        have h2 : BadTop D → RightEdge D := rightEdge_of_badTop
        have h3 : S = nil → ¬ Bad S := by
          rintro rfl h
          exact h
        tauto
    · rintro _ rfl (h | h) <;> exact h
  · intro T h h'
    cases T with
    | nil => exact h
    | node _ S D => exact h'.1.1 h.1

/-! ## 4. Algebra -/

/-- Equation (III). -/
theorem eq_III : X ^ 2 * A ^ 2 - (1 - 3 * X + 3 * X ^ 2) * A + (1 - X) ^ 2 = 0 := by
  have h2 := eq_II
  rw [show A₁ = A - 1 by rw [A_eq]; ring] at h2
  linear_combination -(1 - X) ^ 2 * eq_I - X * A * (1 - X) * h2 - X ^ 2 * A * (A - 1) * eq_F

theorem sq_eq : (1 - 3 * X + X ^ 2 - 2 * X ^ 2 * A₁) ^ 2 =
    (1 - 5 * X + 5 * X ^ 2) * (1 - X + X ^ 2) := by
  have h := eq_III
  rw [A_eq] at h
  linear_combination 4 * X ^ 2 * h

theorem constantCoeff_eq : constantCoeff (1 - 3 * X + X ^ 2 - 2 * X ^ 2 * A₁) = 1 := by simp

/-- Two series with the same square and constant term 1 are equal. -/
theorem sqrt_unique {Q T : ℚ⟦X⟧} (h : Q ^ 2 = T ^ 2) (hQ : constantCoeff Q = 1)
    (hT : constantCoeff T = 1) : Q = T := by
  refine (eq_or_eq_neg_of_sq_eq_sq Q T h).resolve_right fun h' => ?_
  rw [h', map_neg, hT] at hQ
  norm_num at hQ

theorem coeff_A (n : ℕ) : coeff n A = (a n : ℚ) := by
  have : a n = count (fun T => ¬ Bad T) n := by
    classical
    unfold a count
    rw [← Set.ncard_coe_finset]
    congr 1
    ext T
    simp [contains_iff_bad]
  simp [this, A, gf]

theorem a_zero : a 0 = 1 := by
  have h : (a 0 : ℚ) = 1 := by
    rw [← coeff_A, eq_I]
    simp
  exact_mod_cast h

/-! ## 5. The formula -/

/-- The series of the entry: Σ a(n)·xⁿ for n ≥ 1. -/
noncomputable def series : ℚ⟦X⟧ := PowerSeries.mk fun n => if n = 0 then 0 else (a n : ℚ)

/-- √((1 - 5x + 5x²)(1 - x + x²)), that is, the series with that square and constant term 1. There is exactly one. -/
theorem root : ∃! Q : ℚ⟦X⟧,
    Q ^ 2 = (1 - 5 * X + 5 * X ^ 2) * (1 - X + X ^ 2) ∧ constantCoeff Q = 1 :=
  ⟨_, ⟨sq_eq, constantCoeff_eq⟩, fun _ h => sqrt_unique (h.1.trans sq_eq.symm) h.2 constantCoeff_eq⟩

/-- **For every n**: the series Σ a(n)·xⁿ, for n ≥ 1, is (1 - 3x + x² - √((1 - 5x + 5x²)(1 - x + x²))) / (2x²). -/
theorem formula (Q : ℚ⟦X⟧) (hQ : Q ^ 2 = (1 - 5 * X + 5 * X ^ 2) * (1 - X + X ^ 2))
    (h1 : constantCoeff Q = 1) : 2 * X ^ 2 * series = 1 - 3 * X + X ^ 2 - Q := by
  have h : series = A₁ := by
    rw [show A₁ = A - 1 by rw [A_eq]; ring]
    ext n
    rw [series, coeff_mk, map_sub, coeff_A, coeff_one]
    split_ifs with h0
    · rw [h0, a_zero]
      norm_num
    · rw [sub_zero]
  rw [h, sqrt_unique (hQ.trans sq_eq.symm) h1 constantCoeff_eq]
  ring

/-! ## 6. The first 28 terms -/

theorem A_rec : A = 1 - (X + X) + X * X + (X * A + X * A + X * A) -
    (X * (X * A) + X * (X * A) + X * (X * A)) + X * (X * (A * A)) := by
  linear_combination (-1 : ℚ⟦X⟧) * eq_III

theorem a_one : a 1 = 1 := by
  have h := congrArg (coeff (0 + 1)) A_rec
  simp only [map_add, map_sub, coeff_succ_X_mul, coeff_zero_X_mul, coeff_A, a_zero] at h
  simp [coeff_one, coeff_X] at h
  have h' : (a 1 : ℚ) = 1 := by linarith
  exact_mod_cast h'

theorem a_rec (n : ℕ) : a (n + 2) + 3 * a n =
    3 * a (n + 1) + ∑ k ∈ range (n + 1), a k * a (n - k) + if n = 0 then 1 else 0 := by
  have h := congrArg (coeff (n + 1 + 1)) A_rec
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i * a j) n]
  simp only [map_add, map_sub, coeff_succ_X_mul] at h
  simp only [coeff_mul, coeff_A, coeff_one, coeff_X, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    if_false, Nat.add_eq_right] at h
  have h' : ((a (n + 2) + 3 * a n : ℕ) : ℚ) =
      ((3 * a (n + 1) + ∑ ij ∈ antidiagonal n, a ij.1 * a ij.2 + if n = 0 then 1 else 0 : ℕ) : ℚ) := by
    push_cast
    linarith
  exact_mod_cast h'

/-- a(0) = 1 (the empty tree), then a(1), ..., a(28). -/
def data : List ℕ := [1,
  1, 2, 5, 14, 41, 123, 376, 1168, 3678, 11716, 37688, 122261, 399533, 1314023, 4346226, 14447993,
  48245641, 161758744, 544337525, 1837867537, 6224136736, 21137441197, 71967555955, 245610028734,
  840047760601, 2879003326838, 9885519913841, 34003296423370]

theorem data_rec : ∀ n < 27, data.getD (n + 2) 0 + 3 * data.getD n 0 =
    3 * data.getD (n + 1) 0 + ∑ k ∈ range (n + 1), data.getD k 0 * data.getD (n - k) 0 +
      if n = 0 then 1 else 0 := by
  decide +kernel

theorem a_eq_data (n : ℕ) (hn : n ≤ 28) : a n = data.getD n 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => exact a_zero
    | 1 => exact a_one
    | n + 2 =>
      have h := a_rec n
      have h' := data_rec n (by omega)
      rw [ih n (by omega) (by omega), ih (n + 1) (by omega) (by omega),
        sum_congr rfl fun k hk => by
          rw [ih k (by have := mem_range.1 hk; omega) (by have := mem_range.1 hk; omega),
            ih (n - k) (by omega) (by omega)]] at h
      omega

/-- a(1), ..., a(28). The first 14 were already in the entry in December 2026. -/
theorem terms : (List.range 28).map (fun n => a (n + 1)) =
    [1, 2, 5, 14, 41, 123, 376, 1168, 3678, 11716, 37688, 122261, 399533, 1314023, 4346226, 14447993,
      48245641, 161758744, 544337525, 1837867537, 6224136736, 21137441197, 71967555955, 245610028734,
      840047760601, 2879003326838, 9885519913841, 34003296423370] := by
  rw [List.map_congr_left fun n hn => a_eq_data (n + 1) (by have := List.mem_range.1 hn; omega)]
  decide

/-! Only the three standard axioms of Lean should appear: propext, Classical.choice, Quot.sound. -/

#print axioms root
#print axioms formula
#print axioms terms

end A365510
