/-
  QuadraticBases.lean
  ===================
  Lean 4 proof (core library only, no Mathlib, no sorry, no axiom, no native_decide) of the
  results of the paper on the quadratic bases of Section 5: β is a non-integer root of
  x² + tx + N with integers 2 ≤ t ≤ N, and the digits are 0, 1, ..., N.

  The model, and why it is the statement of the paper
  ----------------------------------------------------
  A number u + vβ (u, v integers) is the pair `⟨u, v⟩ : Num`. Multiplication by β is
  `mulBeta t N ⟨u, v⟩ = ⟨-Nv, u - tv⟩`, which is forced by β² = -tβ - N. So `Num` with
  `mulBeta` is the ring Z[x]/(x² + tx + N) with x acting as β (`beta_root` checks that
  β² + tβ + N acts as 0). The value of a word is `eval t N` (Horner, least significant digit
  first), and `g t N k z` is the number of words of length k over {0, ..., N} of value z,
  defined directly by filtering the list `words N k` of all (N + 1)^k words.

  In the paper β is a complex number. The map ⟨u, v⟩ ↦ u + vβ from pairs to complex numbers
  respects sums and multiplication by β for every root β. It is one-to-one exactly when β is
  not rational, and a rational root of a monic integer polynomial is an integer: this is the
  hypothesis "β is not an integer" of Theorem 5.1. Under it, two words have the same value
  in the paper iff they have the same value in the model, so the counts g_k of the paper are
  the `g t N k` of this file. If β is an integer (for instance t = 3, N = 2, β = -1), distinct
  pairs give the same number and the model no longer describes the numbers of the paper; the
  theorems below remain true for pairs but are then not Theorem 5.1. Hence "β is not an
  integer" does not appear as a Lean hypothesis: it is what makes the model faithful, and it
  is where the paper needs it (the points of a pattern are distinct, `distinct`).
  Section 10 checks the faithfulness in the Gaussian case with the genuine complex product.

  The sequences a_k and b_k (compositions of k into parts {1, 3, 5} and {1, 3}) are defined
  by their recurrences, as in RedundantPenney.lean.

  Main results (t : Int, N : Nat, hypotheses 2 ≤ t and t ≤ N):
    Theorem 5.1
      - `quadratic_zero_count`:       g t N k 0 = b_k if t < N, a_k if t = N.
      - `quadratic_max_multiplicity`: g t N k z ≤ g t N k 0 for every z.
      - `quadratic_main`:             both together.
      - `counterexample_t1`:          for t = 1, N = 2, k = 5 the value 2 has 5 words and 0
                                      has 4 (the condition t ≥ 2 cannot be dropped).
    Proposition 2.2, in the general form used in the proof of Theorem 5.1
      - `zero_words_are_block_words`, `zero_words_of_length`: the words of value 0 are
        exactly the concatenations of the blocks 0, (N)(t)(1) if t < N, and
        0, (N)(N)(1), (N)(0)(1)(N-1)(1) if t = N.
      - `block_splitting_unique`: the splitting into blocks is unique.
    Proposition 5.2
      - `neg_base_count`: g^{(-β)}_k(z) = g^{(β)}_k(z + N C_k) (no hypothesis on t, N).
      - `neg_base_bound_iff`, `neg_base_attained_iff`, `neg_quadratic_max`: same maximum in
        the bases β and -β.
      - `gaussian_four_bases`: the bases ±n ± i have the same maximum.
    Theorem 1.1 as a special case (t = 2n, N = n² + 1), with Gaussian integers and the
    complex product, for every n ≥ 1 and for -n + i and -n - i
      - `gaussian_zero_count`, `gaussian_max_multiplicity`.
    Corollary 4.1, in a form without real numbers (see Section 11)
      - `aSeq_upper`, `aSeq_lower`, `bSeq_upper`, `bSeq_lower`.

  How (Sections 3 and 5 of the paper):
    1. One-digit step (Lemma 2.1): `g_step_ndvd`, `g_step_dvd`, valid for every t and N ≥ 1.
    2. Six bounds on sums of g_m over small patterns of points, proved together by induction
       on m: S, P, Q, I, A, B with the sequence b if t < N (`sixB_step`), and S, P, Q, A, B, F
       with the sequence a if t = N (`sixA_step`). In each case x = βy + ρ, the range of ρ is
       split as in the tables of the paper, the children of the points are computed, and each
       cell of the table is closed by `omega` from the bounds at level m.
    3. The bound S and the value at 0 give the theorem.
  `#print axioms` at the end lists only the standard axioms.
-/

namespace QuadraticBases

/-- Standard strong induction on Nat (pure Init). -/
private theorem strong_ind {P : Nat → Prop} (step : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n := by
  have h : ∀ n m, m < n → P m := by
    intro n
    induction n with
    | zero => intro m hm; omega
    | succ n ih =>
      intro m hm
      by_cases hlt : m < n
      · exact ih m hlt
      · have hEq : m = n := by omega
        subst hEq
        exact step m ih
  intro n
  exact h (n + 1) n (by omega)

/-! ## 1. The numbers u + vβ -/

/-- The number `re + co·β`. -/
structure Num where
  re : Int
  co : Int
  deriving DecidableEq, Repr

namespace Num

def zero : Num := ⟨0, 0⟩
def one : Num := ⟨1, 0⟩
def add (a b : Num) : Num := ⟨a.re + b.re, a.co + b.co⟩
def sub (a b : Num) : Num := ⟨a.re - b.re, a.co - b.co⟩

theorem ext_iff {a b : Num} : a = b ↔ a.re = b.re ∧ a.co = b.co := by
  cases a; cases b; simp

end Num

open Num

/-- Multiplication by β, using β² = -tβ - N:  β(u + vβ) = -Nv + (u - tv)β. -/
def mulBeta (t : Int) (N : Nat) (a : Num) : Num := ⟨-((N : Int) * a.co), a.re - t * a.co⟩

/-- γ = β + t, so that βγ = -N. -/
def gam (t : Int) : Num := ⟨t, 1⟩

/-- Value of the word d_0 d_1 ... d_{k-1} (least significant digit first): Σ d_j β^j (Horner). -/
def eval (t : Int) (N : Nat) : List Nat → Num
  | [] => zero
  | d :: ds => add ⟨(d : Int), 0⟩ (mulBeta t N (eval t N ds))

/-- All words of length k over the digits {0, 1, ..., N}. -/
def words (N : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => (List.range (N + 1)).flatMap (fun d => (words N k).map (d :: ·))

/-- g t N k z = number of words of length k over {0, ..., N} with value z. -/
def g (t : Int) (N k : Nat) (z : Num) : Nat :=
  ((words N k).filter (fun w => eval t N w == z)).length

/-- Compositions of k into parts {1, 3, 5} (OEIS A060961), by its recurrence. -/
def aSeq : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | k + 5 => aSeq (k + 4) + aSeq (k + 2) + aSeq k

/-- Compositions of k into parts {1, 3} (OEIS A000930), by its recurrence. -/
def bSeq : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | k + 3 => bSeq (k + 2) + bSeq k

/-! ## 2. The one-digit step -/

/-- step t N y s = βy + s. -/
def step (t : Int) (N : Nat) (y : Num) (s : Int) : Num :=
  ⟨s - (N : Int) * y.co, y.re - t * y.co⟩

theorem step_eq (t : Int) (N : Nat) (y : Num) (s : Int) :
    step t N y s = add ⟨s, 0⟩ (mulBeta t N y) := by
  simp only [step, add, mulBeta, Num.ext_iff]; omega

theorem eval_cons (t : Int) (N : Nat) (d : Nat) (ds : List Nat) :
    eval t N (d :: ds) = step t N (eval t N ds) (d : Int) := (step_eq t N _ _).symm

/-- (F1) βγ = -N. -/
theorem mulBeta_gam (t : Int) (N : Nat) : mulBeta t N (gam t) = ⟨-(N : Int), 0⟩ := by
  simp only [mulBeta, gam, Num.ext_iff, Int.mul_one]; constructor <;> first | trivial | omega

/-- Multiplication by an integer. -/
def smul (c : Int) (a : Num) : Num := ⟨c * a.re, c * a.co⟩

/-- β² + tβ + N acts as 0: `Num` with `mulBeta` is Z[x]/(x² + tx + N). -/
theorem beta_root (t : Int) (N : Nat) (a : Num) :
    add (add (mulBeta t N (mulBeta t N a)) (smul t (mulBeta t N a))) (smul (N : Int) a) =
      zero := by
  cases a
  simp only [mulBeta, smul, add, zero, Num.ext_iff]
  constructor <;> grind

/-- Conventions (least significant digit first), on blocks of value 0 from the paper:
    221 and 20111 for β = -1 + i (t = N = 2), (7)(6)(1) for β = -3 + √2 (t = 6, N = 7),
    30121 for β = (-3 + i√3)/2 (t = N = 3). -/
example : eval 2 2 [2, 2, 1] = zero ∧ eval 2 2 [2, 0, 1, 1, 1] = zero ∧
    eval 6 7 [7, 6, 1] = zero ∧ eval 3 3 [3, 0, 1, 2, 1] = zero := by decide

/-- u - qγ. -/
def subG (t : Int) (u : Num) (q : Int) : Num := ⟨u.re - t * q, u.co - q⟩

/-- d + βw = βu + s  iff  N ∣ s - d and w = u - ((s - d)/N)γ. -/
theorem step_eq_iff (t : Int) (N : Nat) (hN : 0 < N) (u w : Num) (d s : Int) :
    step t N w d = step t N u s ↔
      (s - d) % (N : Int) = 0 ∧ w = subG t u ((s - d) / (N : Int)) := by
  have hNpos : (0 : Int) < (N : Int) := by omega
  cases u with | mk u1 u2 =>
  cases w with | mk w1 w2 =>
  simp only [step, subG, Num.ext_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hre : s - d = (N : Int) * (u2 - w2) := by rw [Int.mul_sub]; omega
    have hmod : (s - d) % (N : Int) = 0 := by rw [hre, Int.mul_emod_right]
    have hq : (s - d) / (N : Int) = u2 - w2 := by
      rw [hre, Int.mul_ediv_cancel_left _ (by omega)]
    refine ⟨hmod, ?_⟩
    rw [hq, Int.mul_sub]
    omega
  · rintro ⟨hmod, h1, h2⟩
    have hdiv := Int.mul_ediv_add_emod (s - d) (N : Int)
    rw [hmod, Int.add_zero] at hdiv
    generalize (s - d) / (N : Int) = q at hdiv h1 h2
    subst h1 h2
    simp only [Int.mul_sub]
    omega

private theorem filter_flatMap_len {α β : Type} (p : β → Bool) (f : α → List β) :
    ∀ l : List α, ((l.flatMap f).filter p).length =
      (l.map (fun a => ((f a).filter p).length)).sum
  | [] => rfl
  | a :: as => by
    simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons, List.sum_cons]
    rw [filter_flatMap_len p f as]

private theorem sum_map_ite_eq {α : Type} [DecidableEq α] (l : List α) (f : α → Nat) :
    ∀ a : α, l.Nodup → a ∈ l →
      (l.map (fun x => if x = a then f x else 0)).sum = f a := by
  induction l with
  | nil => intro a _ ha; cases ha
  | cons y ys ih =>
    intro a hnd ha
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hya : y = a
    · subst hya
      simp only [↓reduceIte]
      have hzero : (ys.map (fun x => if x = y then f x else 0)).sum = 0 := by
        have hnil : ∀ x ∈ ys, (if x = y then f x else 0) = 0 := by
          intro x hx
          have hne : x ≠ y := fun h => hnd.1 (h ▸ hx)
          simp only [hne, ↓reduceIte]
        clear ih ha hnd
        induction ys with
        | nil => rfl
        | cons z zs ihz =>
          simp only [List.map_cons, List.sum_cons]
          rw [hnil z (by simp), ihz (fun x hx => hnil x (by simp [hx]))]
      rw [hzero, Nat.add_zero]
    · simp only [hya, ↓reduceIte, Nat.zero_add]
      have ha' : a ∈ ys := by
        cases ha with
        | head => exact absurd rfl hya
        | tail _ h => exact h
      exact ih a hnd.2 ha'

private theorem list_sum_zero {α : Type} (l : List α) (f : α → Nat) (h : ∀ x ∈ l, f x = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

private theorem filter_map_cons (t : Int) (N : Nat) (hN : 0 < N) (k d : Nat) (u : Num) (s : Int) :
    (((words N k).map (d :: ·)).filter
      (fun w => eval t N w == step t N u s)).length =
      if (s - (d : Int)) % (N : Int) = 0 then
        g t N k (subG t u ((s - (d : Int)) / (N : Int)))
      else 0 := by
  rw [List.filter_map]
  simp only [List.length_map, Function.comp_def, eval_cons]
  by_cases hmod : (s - (d : Int)) % (N : Int) = 0
  · simp only [hmod, ↓reduceIte, g]
    congr 1
    apply List.filter_congr
    intro w _
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, step_eq_iff t N hN, hmod, true_and]
  · simp only [hmod, ↓reduceIte]
    have hfilt : (words N k).filter
        (fun w => step t N (eval t N w) (d : Int) == step t N u s) = [] := by
      rw [List.filter_eq_nil_iff]
      intro w _
      simp only [beq_iff_eq]
      intro hEq
      rw [step_eq_iff t N hN] at hEq
      exact hmod hEq.1
    rw [hfilt]; rfl

theorem g_zero (t : Int) (N : Nat) (z : Num) : g t N 0 z = if z = zero then 1 else 0 := by
  unfold g words
  simp only [List.filter, eval]
  by_cases h : z = zero
  · subst h; decide
  · have h' : (zero == z) = false := by
      cases hEq : (zero == z)
      · rfl
      · exact absurd (eq_of_beq hEq).symm h
    rw [h']; simp [h]

/-- One-digit step (Lemma 2.1 of the paper), case N ∤ s. -/
theorem g_step_ndvd (t : Int) (N : Nat) (hN : 0 < N) (k : Nat) (u : Num) (s : Int)
    (hndvd : s % (N : Int) ≠ 0) :
    g t N (k + 1) (step t N u s) = g t N k (subG t u (s / (N : Int))) := by
  change ((words N (k + 1)).filter _).length = _
  simp only [words]
  rw [filter_flatMap_len]
  have hNpos : (N : Int) > 0 := by omega
  let r : Nat := (s % (N : Int)).toNat
  have hr_eq : (r : Int) = s % (N : Int) := by
    have hnn := Int.emod_nonneg s (by omega : (N : Int) ≠ 0)
    exact Int.toNat_of_nonneg hnn
  have hr_lt : r < N + 1 := by
    have hlt := Int.emod_lt_of_pos s hNpos
    omega
  have hr_pos : 0 < (r : Int) := by omega
  have h_eq : (List.range (N + 1)).map
      (fun d => (((words N k).map (d :: ·)).filter
        (fun w => eval t N w == step t N u s)).length) =
      (List.range (N + 1)).map
      (fun d => if d = r then g t N k (subG t u (s / (N : Int))) else 0) := by
    apply List.map_congr_left
    intro d hd
    rw [List.mem_range] at hd
    rw [filter_map_cons t N hN]
    by_cases hdr : d = r
    · subst hdr
      have hmod0 : (s - (r : Int)) % (N : Int) = 0 := by
        rw [hr_eq]
        have h1 := Int.mul_ediv_add_emod s (N : Int)
        have h2 : s - s % (N : Int) = (N : Int) * (s / (N : Int)) := by omega
        rw [h2, Int.mul_emod_right]
      have hdiv_eq : (s - (r : Int)) / (N : Int) = s / (N : Int) := by
        rw [hr_eq]
        have h1 := Int.mul_ediv_add_emod s (N : Int)
        have h2 : s - s % (N : Int) = (N : Int) * (s / (N : Int)) := by omega
        rw [h2, Int.mul_ediv_cancel_left _ (by omega)]
      simp only [hmod0, ↓reduceIte, hdiv_eq]
    · have hmod_ne : (s - (d : Int)) % (N : Int) ≠ 0 := by
        intro h0
        have h1 := Int.mul_ediv_add_emod s (N : Int)
        have h2 := Int.mul_ediv_add_emod (s - (d : Int)) (N : Int)
        rw [h0, Int.add_zero] at h2
        have hdiff : (r : Int) - (d : Int) =
            (N : Int) * ((s - (d : Int)) / (N : Int) - s / (N : Int)) := by
          rw [Int.mul_sub]; omega
        generalize hkq : (s - (d : Int)) / (N : Int) - s / (N : Int) = kq at hdiff
        have hlt : (r : Int) < (N : Int) := by rw [hr_eq]; exact Int.emod_lt_of_pos s hNpos
        have hd_le : (d : Int) ≤ (N : Int) := by omega
        by_cases hk0 : kq = 0
        · rw [hk0] at hdiff; omega
        · by_cases hkpos : kq ≥ 1
          · have : (N : Int) * kq ≥ (N : Int) * 1 :=
              Int.mul_le_mul_of_nonneg_left hkpos (by omega)
            omega
          · have hkneg : kq ≤ -1 := by omega
            have : (N : Int) * kq ≤ (N : Int) * (-1) :=
              Int.mul_le_mul_of_nonneg_left hkneg (by omega)
            omega
      simp only [hmod_ne, hdr, ↓reduceIte]
  rw [h_eq]
  exact sum_map_ite_eq (List.range (N + 1))
    (fun _ => g t N k (subG t u (s / (N : Int)))) r List.nodup_range (List.mem_range.mpr hr_lt)

/-- One-digit step (Lemma 2.1 of the paper), case N ∣ s: the digits 0 and N both fit. -/
theorem g_step_dvd (t : Int) (N : Nat) (hN : 0 < N) (k : Nat) (u : Num) (s : Int)
    (hdvd : s % (N : Int) = 0) :
    g t N (k + 1) (step t N u s) =
      g t N k (subG t u (s / (N : Int))) + g t N k (subG t u (s / (N : Int) - 1)) := by
  change ((words N (k + 1)).filter _).length = _
  simp only [words]
  rw [filter_flatMap_len]
  have hNpos : (N : Int) > 0 := by omega
  have hrange : List.range (N + 1) = 0 :: ((List.range (N - 1)).map (· + 1) ++ [N]) := by
    have h2 : N + 1 = (N - 1) + 1 + 1 := by omega
    rw [h2, List.range_succ, List.range_succ_eq_map]
    simp only [List.cons_append, show N - 1 + 1 = N by omega]
  rw [hrange]
  simp only [List.map_cons, List.map_append, List.map_nil, List.sum_cons, List.sum_append,
    List.sum_nil, Nat.add_zero]
  rw [filter_map_cons t N hN, filter_map_cons t N hN]
  have h0 : (s - ((0 : Nat) : Int)) % (N : Int) = 0 := by simpa using hdvd
  have hNN : (s - (N : Int)) % (N : Int) = 0 := by
    have : s - (N : Int) = s + (N : Int) * (-1) := by omega
    rw [this, Int.add_mul_emod_self_left]; exact hdvd
  have hdiv0 : (s - ((0 : Nat) : Int)) / (N : Int) = s / (N : Int) := by simp
  have hdivN : (s - (N : Int)) / (N : Int) = s / (N : Int) - 1 := by
    have h1 := Int.mul_ediv_add_emod s (N : Int)
    rw [hdvd, Int.add_zero] at h1
    have h2 : s - (N : Int) = (N : Int) * (s / (N : Int) - 1) := by
      rw [Int.mul_sub, Int.mul_one]; omega
    rw [h2, Int.mul_ediv_cancel_left _ (by omega)]
  have hmid : (((List.range (N - 1)).map (· + 1)).map
      (fun d => (((words N k).map (d :: ·)).filter
        (fun w => eval t N w == step t N u s)).length)).sum = 0 := by
    apply list_sum_zero
    intro d hd
    rw [List.mem_map] at hd
    obtain ⟨j, hj, rfl⟩ := hd
    rw [List.mem_range] at hj
    rw [filter_map_cons t N hN]
    have hne : (s - ((j + 1 : Nat) : Int)) % (N : Int) ≠ 0 := by
      intro h0'
      have h1 := Int.mul_ediv_add_emod s (N : Int)
      have h2 := Int.mul_ediv_add_emod (s - ((j + 1 : Nat) : Int)) (N : Int)
      rw [hdvd, Int.add_zero] at h1
      rw [h0', Int.add_zero] at h2
      have hdiff : ((j + 1 : Nat) : Int) =
          (N : Int) * (s / (N : Int) - (s - ((j + 1 : Nat) : Int)) / (N : Int)) := by
        rw [Int.mul_sub]; omega
      generalize hkq : s / (N : Int) - (s - ((j + 1 : Nat) : Int)) / (N : Int) = kq at hdiff
      have hj1 : 0 < ((j + 1 : Nat) : Int) := by omega
      have hj2 : ((j + 1 : Nat) : Int) < (N : Int) := by omega
      by_cases hk0 : kq ≤ 0
      · have : (N : Int) * kq ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hk0
        omega
      · have hk1 : kq ≥ 1 := by omega
        have : (N : Int) * kq ≥ (N : Int) * 1 := Int.mul_le_mul_of_nonneg_left hk1 (by omega)
        omega
    simp only [hne, ↓reduceIte]
  rw [hmid, Nat.zero_add]
  simp only [h0, hNN, hdiv0, hdivN, ↓reduceIte]

/-! ### The one-digit step at the residues used below -/

private theorem subG_zero (t : Int) (u : Num) : subG t u 0 = u := by
  cases u; simp [subG]

private theorem subG_neg_one (t : Int) (u : Num) : subG t u (-1) = add u (gam t) := by
  cases u; simp only [subG, add, gam, Num.ext_iff, Int.mul_neg, Int.mul_one]
  constructor <;> omega

private theorem subG_one (t : Int) (u : Num) : subG t u 1 = sub u (gam t) := by
  cases u; simp only [subG, sub, gam, Int.mul_one]

/-- 0 < s < N: one child, w. -/
theorem g_ltN (t : Int) (N : Nat) (hN : 0 < N) (m : Nat) (w : Num) (s : Int)
    (hs1 : 0 < s) (hs2 : s < (N : Int)) :
    g t N (m + 1) (step t N w s) = g t N m w := by
  rw [g_step_ndvd t N hN m w s (by rw [Int.emod_eq_of_lt (by omega) hs2]; omega)]
  rw [Int.ediv_eq_zero_of_lt (by omega) hs2, subG_zero]

/-- s = N: two children, w - γ and w. -/
theorem g_eqN (t : Int) (N : Nat) (hN : 0 < N) (m : Nat) (w : Num) (s : Int)
    (hs : s = (N : Int)) :
    g t N (m + 1) (step t N w s) = g t N m (sub w (gam t)) + g t N m w := by
  subst hs
  have hNpos : (N : Int) > 0 := by omega
  rw [g_step_dvd t N hN m w (N : Int) Int.emod_self]
  rw [Int.ediv_self (by omega), show (1 : Int) - 1 = 0 from rfl, subG_one, subG_zero]

/-- N < s < 2N: one child, w - γ. -/
theorem g_gtN (t : Int) (N : Nat) (hN : 0 < N) (m : Nat) (w : Num) (s : Int)
    (hs1 : (N : Int) < s) (hs2 : s < 2 * (N : Int)) :
    g t N (m + 1) (step t N w s) = g t N m (sub w (gam t)) := by
  have hNpos : (N : Int) > 0 := by omega
  have hmod : s % (N : Int) = s - (N : Int) := by
    calc s % (N : Int)
        = ((s - (N : Int)) + (N : Int) * 1) % (N : Int) := by congr 1; omega
      _ = (s - (N : Int)) % (N : Int) := Int.add_mul_emod_self_left _ _ _
      _ = s - (N : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  have hdiv : s / (N : Int) = 1 := by
    have h1 := Int.mul_ediv_add_emod s (N : Int)
    rw [hmod] at h1
    have : (N : Int) * (s / (N : Int)) = (N : Int) * 1 := by omega
    exact Int.eq_of_mul_eq_mul_left (by omega) this
  rw [g_step_ndvd t N hN m w s (by rw [hmod]; omega), hdiv, subG_one]

/-- s = 0: two children, w and w + γ. -/
theorem g_s0 (t : Int) (N : Nat) (hN : 0 < N) (m : Nat) (w : Num) (s : Int) (hs : s = 0) :
    g t N (m + 1) (step t N w s) = g t N m w + g t N m (add w (gam t)) := by
  subst hs
  rw [g_step_dvd t N hN m w 0 (by simp)]
  simp only [Int.zero_ediv, show (0 : Int) - 1 = -1 from rfl, subG_zero, subG_neg_one]

/-- -N < s < 0: one child, w + γ. -/
theorem g_neg (t : Int) (N : Nat) (hN : 0 < N) (m : Nat) (w : Num) (s : Int)
    (hs1 : -(N : Int) < s) (hs2 : s < 0) :
    g t N (m + 1) (step t N w s) = g t N m (add w (gam t)) := by
  have hNpos : (N : Int) > 0 := by omega
  have hmod : s % (N : Int) = s + (N : Int) := by
    calc s % (N : Int)
        = ((s + (N : Int)) + (N : Int) * (-1)) % (N : Int) := by congr 1; omega
      _ = (s + (N : Int)) % (N : Int) := Int.add_mul_emod_self_left _ _ _
      _ = s + (N : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  have hdiv : s / (N : Int) = -1 := by
    have h1 := Int.mul_ediv_add_emod s (N : Int)
    rw [hmod] at h1
    have : (N : Int) * (s / (N : Int)) = (N : Int) * (-1) := by omega
    exact Int.eq_of_mul_eq_mul_left (by omega) this
  rw [g_step_ndvd t N hN m w s (by rw [hmod]; omega), hdiv, subG_neg_one]

/-- (F2) Every x is βy + ρ with 0 ≤ ρ < N. -/
theorem decomp (t : Int) (N : Nat) (hN : 0 < N) (x : Num) :
    ∃ y ρ, x = step t N y ρ ∧ 0 ≤ ρ ∧ ρ < (N : Int) := by
  have hNpos : (N : Int) > 0 := by omega
  refine ⟨⟨x.co - t * (x.re / (N : Int)), -(x.re / (N : Int))⟩, x.re % (N : Int), ?_,
    Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hNpos⟩
  have h := Int.mul_ediv_add_emod x.re (N : Int)
  cases x with | mk a b =>
  simp only [step, Num.ext_iff, Int.mul_neg] at h ⊢
  generalize a / (N : Int) = q at h ⊢
  generalize a % (N : Int) = r at h ⊢
  constructor <;> omega

/-! ### The five points x, x+1, x+γ, x+γ-1, x+1-γ for x = βy + ρ, and their children -/

private theorem off_one (t : Int) (N : Nat) (y : Num) (ρ : Int) :
    add (step t N y ρ) one = step t N y (ρ + 1) := by
  cases y
  simp only [step, add, one, Num.ext_iff]
  constructor <;> omega

private theorem off_gam (t : Int) (N : Nat) (y : Num) (ρ : Int) :
    add (step t N y ρ) (gam t) = step t N (add y one) (ρ + t) := by
  cases y
  simp only [step, add, one, gam, Num.ext_iff, Int.add_zero]
  constructor <;> omega

private theorem off_gam1 (t : Int) (N : Nat) (y : Num) (ρ : Int) :
    sub (add (step t N y ρ) (gam t)) one = step t N (add y one) (ρ + t - 1) := by
  cases y
  simp only [step, add, sub, one, gam, Num.ext_iff, Int.add_zero, Int.sub_zero]
  constructor <;> omega

private theorem off_f (t : Int) (N : Nat) (y : Num) (ρ : Int) :
    sub (add (step t N y ρ) one) (gam t) = step t N (sub y one) (ρ + 1 - t) := by
  cases y
  simp only [step, add, sub, one, gam, Num.ext_iff, Int.add_zero, Int.sub_zero]
  constructor <;> omega

section kids
variable (t : Int) (N : Nat) (hN : 0 < N) (m : Nat) (y : Num) (ρ : Int)
include hN

private theorem kX0 (h : ρ = 0) :
    g t N (m + 1) (step t N y ρ) = g t N m y + g t N m (add y (gam t)) :=
  g_s0 t N hN m y ρ h

private theorem kXp (h1 : 0 < ρ) (h2 : ρ < (N : Int)) :
    g t N (m + 1) (step t N y ρ) = g t N m y :=
  g_ltN t N hN m y ρ h1 h2

private theorem k1p (h1 : 0 < ρ + 1) (h2 : ρ + 1 < (N : Int)) :
    g t N (m + 1) (add (step t N y ρ) one) = g t N m y := by
  rw [off_one]; exact g_ltN t N hN m y _ h1 h2

private theorem k1N (h : ρ + 1 = (N : Int)) :
    g t N (m + 1) (add (step t N y ρ) one) = g t N m (sub y (gam t)) + g t N m y := by
  rw [off_one]; exact g_eqN t N hN m y _ h

private theorem kGl (h1 : 0 < ρ + t) (h2 : ρ + t < (N : Int)) :
    g t N (m + 1) (add (step t N y ρ) (gam t)) = g t N m (add y one) := by
  rw [off_gam]; exact g_ltN t N hN m _ _ h1 h2

private theorem kGe (h : ρ + t = (N : Int)) :
    g t N (m + 1) (add (step t N y ρ) (gam t)) =
      g t N m (sub (add y one) (gam t)) + g t N m (add y one) := by
  rw [off_gam]; exact g_eqN t N hN m _ _ h

private theorem kGg (h1 : (N : Int) < ρ + t) (h2 : ρ + t < 2 * (N : Int)) :
    g t N (m + 1) (add (step t N y ρ) (gam t)) = g t N m (sub (add y one) (gam t)) := by
  rw [off_gam]; exact g_gtN t N hN m _ _ h1 h2

private theorem kHl (h1 : 0 < ρ + t - 1) (h2 : ρ + t - 1 < (N : Int)) :
    g t N (m + 1) (sub (add (step t N y ρ) (gam t)) one) = g t N m (add y one) := by
  rw [off_gam1]; exact g_ltN t N hN m _ _ h1 h2

private theorem kHe (h : ρ + t - 1 = (N : Int)) :
    g t N (m + 1) (sub (add (step t N y ρ) (gam t)) one) =
      g t N m (sub (add y one) (gam t)) + g t N m (add y one) := by
  rw [off_gam1]; exact g_eqN t N hN m _ _ h

private theorem kHg (h1 : (N : Int) < ρ + t - 1) (h2 : ρ + t - 1 < 2 * (N : Int)) :
    g t N (m + 1) (sub (add (step t N y ρ) (gam t)) one) =
      g t N m (sub (add y one) (gam t)) := by
  rw [off_gam1]; exact g_gtN t N hN m _ _ h1 h2

private theorem kFn (h1 : -(N : Int) < ρ + 1 - t) (h2 : ρ + 1 - t < 0) :
    g t N (m + 1) (sub (add (step t N y ρ) one) (gam t)) =
      g t N m (add (sub y one) (gam t)) := by
  rw [off_f]; exact g_neg t N hN m _ _ h1 h2

private theorem kF0 (h : ρ + 1 - t = 0) :
    g t N (m + 1) (sub (add (step t N y ρ) one) (gam t)) =
      g t N m (sub y one) + g t N m (add (sub y one) (gam t)) := by
  rw [off_f]; exact g_s0 t N hN m _ _ h

end kids

/-! ### Identities between neighbouring points (u = y + 1 - γ) -/

private theorem e_a1 (y : Num) : sub (add y one) one = y := by
  cases y; simp only [add, sub, one, Num.ext_iff]; constructor <;> omega

private theorem e_yg1 (t : Int) (y : Num) : add (sub y (gam t)) (gam t) = y := by
  cases y; simp only [add, sub, gam, Num.ext_iff]; constructor <;> omega

private theorem e_yg2 (t : Int) (y : Num) :
    add (sub y (gam t)) one = sub (add y one) (gam t) := by
  cases y; simp only [add, sub, gam, one, Num.ext_iff]; constructor <;> omega

private theorem e_y1 (t : Int) (y : Num) :
    sub (add (add y one) (gam t)) one = add y (gam t) := by
  cases y; simp only [add, sub, gam, one, Num.ext_iff]; constructor <;> omega

private theorem e_m1 (y : Num) : add (sub y one) one = y := by
  cases y; simp only [add, sub, one, Num.ext_iff]; constructor <;> omega

private theorem e_m2 (t : Int) (y : Num) :
    sub (add y (gam t)) one = add (sub y one) (gam t) := by
  cases y; simp only [add, sub, gam, one, Num.ext_iff]; constructor <;> omega

/-! ### Level 0: g_0 is the indicator of 0, and the points of a pattern are distinct -/

private theorem ind1 (t : Int) (N : Nat) (p : Num) : g t N 0 p ≤ 1 := by
  rw [g_zero]; split <;> omega

private theorem ind2 (t : Int) (N : Nat) (p q : Num) (hpq : p ≠ q) :
    g t N 0 p + g t N 0 q ≤ 1 := by
  rw [g_zero, g_zero]
  by_cases hp : p = zero
  · have hq : ¬q = zero := fun hq => hpq (hp.trans hq.symm)
    simp [hp, hq]
  · simp only [hp, ↓reduceIte]; split <;> omega

private theorem ind3 (t : Int) (N : Nat) (p q r : Num) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    g t N 0 p + g t N 0 q + g t N 0 r ≤ 1 := by
  by_cases hp : p = zero
  · have hq : ¬q = zero := fun hq => hpq (hp.trans hq.symm)
    have hr : ¬r = zero := fun hr => hpr (hp.trans hr.symm)
    rw [g_zero t N p, g_zero t N q, g_zero t N r]; simp [hp, hq, hr]
  · have h := ind2 t N q r hqr
    rw [g_zero t N p]; simp only [hp, ↓reduceIte]; omega

private theorem ind4 (t : Int) (N : Nat) (p q r s : Num) (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) :
    g t N 0 p + g t N 0 q + g t N 0 r + g t N 0 s ≤ 1 := by
  by_cases hp : p = zero
  · have hq : ¬q = zero := fun hq => hpq (hp.trans hq.symm)
    have hr : ¬r = zero := fun hr => hpr (hp.trans hr.symm)
    have hs : ¬s = zero := fun hs => hps (hp.trans hs.symm)
    rw [g_zero t N p, g_zero t N q, g_zero t N r, g_zero t N s]; simp [hp, hq, hr, hs]
  · have h := ind3 t N q r s hqr hqs hrs
    rw [g_zero t N p]; simp only [hp, ↓reduceIte]; omega

/-- In the model the points of each pattern are distinct, whatever t: the coefficient of β or
    the integer part differs. (In the paper this is where "β is not an integer" is used.) -/
private theorem distinct (t : Int) (x : Num) :
    x ≠ add x one ∧ x ≠ add x (gam t) ∧ x ≠ sub (add x (gam t)) one ∧
    x ≠ sub (add x one) (gam t) ∧ add x one ≠ add x (gam t) ∧
    add x one ≠ sub (add x one) (gam t) ∧ add x (gam t) ≠ sub (add x one) (gam t) ∧
    sub (add x (gam t)) one ≠ add x (gam t) := by
  cases x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro h; simp only [add, sub, gam, one, Num.ext_iff] at h; omega

/-! ## 3. The sequences a and b, extended to small negative indices -/

/-- aPrev1 m = a_{m-1}, with a_{-1} = 0. -/
def aPrev1 : Nat → Nat
  | 0 => 0
  | m + 1 => aSeq m

/-- aPrev2 m = a_{m-2}, with a_{-2} = a_{-1} = 0. -/
def aPrev2 : Nat → Nat
  | 0 => 0
  | 1 => 0
  | m + 2 => aSeq m

/-- bPrev m = b_{m-1}, with b_{-1} = 0. -/
def bPrev : Nat → Nat
  | 0 => 0
  | m + 1 => bSeq m

theorem aSeq_mono_step (k : Nat) : aSeq k ≤ aSeq (k + 1) := by
  match k with
  | 0 | 1 | 2 | 3 => decide
  | m + 4 => simp [aSeq]; omega

/-- a_m + a_{m-2} ≤ a_{m+1}. -/
theorem aSeq_Q_le (m : Nat) : aSeq m + aPrev2 m ≤ aSeq (m + 1) := by
  match m with
  | 0 | 1 | 2 | 3 => decide
  | k + 4 =>
    show aSeq (k + 4) + aSeq (k + 2) ≤ aSeq (k + 5)
    have h : aSeq (k + 5) = aSeq (k + 4) + aSeq (k + 2) + aSeq k := rfl
    omega

theorem aPrev2_succ (m : Nat) : aPrev2 (m + 1) = aPrev1 m := by
  cases m <;> rfl

/-- a_{m-2} ≤ a_{m-1}. -/
theorem aPrev2_le_aPrev1 (m : Nat) : aPrev2 m ≤ aPrev1 m := by
  match m with
  | 0 | 1 => decide
  | k + 2 => exact aSeq_mono_step k

/-- a_{m+1} + a_{m-1} ≤ a_{m+2}. -/
theorem aSeq_A_le (m : Nat) : aSeq (m + 1) + aPrev1 m ≤ aSeq (m + 2) := by
  have h := aSeq_Q_le (m + 1)
  rw [aPrev2_succ] at h
  exact h

/-- a_{m+3} = a_{m+2} + a_m + a_{m-2} for every m ≥ 0. -/
theorem aSeq_rec3 (m : Nat) : aSeq (m + 3) = aSeq (m + 2) + aSeq m + aPrev2 m := by
  match m with
  | 0 | 1 => decide
  | k + 2 => rfl

theorem bSeq_mono_step (m : Nat) : bSeq m ≤ bSeq (m + 1) := by
  match m with
  | 0 | 1 => decide
  | k + 2 => simp [bSeq]

theorem bSeq_I_bound (m : Nat) : bSeq m + bPrev m ≤ bSeq (m + 2) := by
  match m with
  | 0 | 1 => decide
  | k + 2 =>
    change bSeq (k + 2) + bSeq (k + 1) ≤ bSeq (k + 4)
    have h1 : bSeq (k + 4) = bSeq (k + 3) + bSeq (k + 1) := rfl
    have h2 : bSeq (k + 2) ≤ bSeq (k + 3) := bSeq_mono_step (k + 2)
    omega

theorem bSeq_double_bound (m : Nat) : 2 * bSeq (m + 1) ≤ bSeq (m + 3) := by
  match m with
  | 0 | 1 => decide
  | k + 2 =>
    change 2 * bSeq (k + 3) ≤ bSeq (k + 5)
    have h1 : bSeq (k + 5) = bSeq (k + 4) + bSeq (k + 2) := rfl
    have h2 : bSeq (k + 4) = bSeq (k + 3) + bSeq (k + 1) := rfl
    have h3 : bSeq (k + 3) = bSeq (k + 2) + bSeq k := rfl
    have h4 : bSeq k ≤ bSeq (k + 1) := bSeq_mono_step k
    omega

theorem bSeq_sum_prev_bound (m : Nat) : bSeq m + bPrev m + bSeq (m + 1) ≤ bSeq (m + 3) := by
  match m with
  | 0 | 1 => decide
  | k + 2 =>
    change bSeq (k + 2) + bSeq (k + 1) + bSeq (k + 3) ≤ bSeq (k + 5)
    have h1 : bSeq (k + 5) = bSeq (k + 4) + bSeq (k + 2) := rfl
    have h2 : bSeq (k + 4) = bSeq (k + 3) + bSeq (k + 1) := rfl
    omega

/-! ## 4. Case t < N: the patterns S, P, Q, I, A, B with the bounds in b -/

/-- The six claims at level m and at one anchor x (Section 3.1 of the paper, column "n ≥ 2",
    with γ = β + t):
    S: x;  P: x, x+γ;  Q: x, x+γ-1;  I: x, x+1;  A: x, x+1, x+γ;  B: x, x+γ-1, x+γ. -/
def SixBAt (t : Int) (N m : Nat) (x : Num) : Prop :=
  g t N m x ≤ bSeq m ∧
  g t N m x + g t N m (add x (gam t)) ≤ bSeq (m + 1) ∧
  g t N m x + g t N m (sub (add x (gam t)) one) ≤ bSeq (m + 1) ∧
  g t N m x + g t N m (add x one) ≤ bSeq m + bPrev m ∧
  g t N m x + g t N m (add x one) + g t N m (add x (gam t)) ≤ bSeq (m + 2) ∧
  g t N m x + g t N m (sub (add x (gam t)) one) + g t N m (add x (gam t)) ≤ bSeq (m + 2)

/-- The six claims at level m, at every anchor. -/
def SixB (t : Int) (N m : Nat) : Prop := ∀ x : Num, SixBAt t N m x

private theorem sixB_zero (t : Int) (N : Nat) : SixB t N 0 := by
  intro x
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := distinct t x
  exact ⟨ind1 t N _, ind2 t N _ _ d2, ind2 t N _ _ d3, ind2 t N _ _ d1,
    ind3 t N _ _ _ d1 d2 d5, ind3 t N _ _ _ d3 d2 d8⟩

/-- Induction step for 2 ≤ t < N (tables of Section 3.3, with 2n replaced by t; for t = 2 the
    fourth and sixth ranges of ρ are the same row ρ = N - 1, as in the proof of Theorem 5.1).
    Each of the 6 × 7 cells is closed by `omega` from the claims at level m listed below. -/
private theorem sixB_step (t : Int) (N : Nat) (ht : 2 ≤ t) (htN : t < (N : Int)) (m : Nat)
    (ih : SixB t N m) : SixB t N (m + 1) := by
  have hN : 0 < N := by omega
  have hMono : bSeq m ≤ bSeq (m + 1) := bSeq_mono_step m
  have hMono1 : bSeq (m + 1) ≤ bSeq (m + 2) := bSeq_mono_step (m + 1)
  have hI_b : bSeq m + bPrev m ≤ bSeq (m + 2) := bSeq_I_bound m
  have h2b1 : 2 * bSeq (m + 1) ≤ bSeq (m + 2) + bSeq m := bSeq_double_bound m
  have hIQ : bSeq m + bPrev m + bSeq (m + 1) ≤ bSeq (m + 2) + bSeq m := bSeq_sum_prev_bound m
  have e1 : bSeq (m + 1 + 1) = bSeq (m + 2) := rfl
  have e2 : bSeq (m + 1 + 2) = bSeq (m + 2) + bSeq m := rfl
  have e3 : bPrev (m + 1) = bSeq m := rfl
  intro x
  obtain ⟨y, ρ, rfl, h0, h1⟩ := decomp t N hN x
  -- the claims at level m, at the anchors y, y + 1, u = y + 1 - γ, y - γ used in the tables
  obtain ⟨hSy, hPy, -, hIy, hAy, -⟩ := ih y
  obtain ⟨hSy1, -, hQy1, -, -, -⟩ := ih (add y one)
  obtain ⟨hSu, hPu, hQu, -, -, hBu⟩ := ih (sub (add y one) (gam t))
  obtain ⟨-, hPyg, -, -, -, -⟩ := ih (sub y (gam t))
  simp only [e_a1, e_yg1, e_y1] at hPu hPyg hQu hQy1 hBu
  -- the ranges of ρ
  have rows : ρ = 0 ∨ (1 ≤ ρ ∧ ρ ≤ (N : Int) - t - 1) ∨ ρ = (N : Int) - t ∨
      (ρ = (N : Int) - t + 1 ∧ 3 ≤ t) ∨ (ρ = (N : Int) - 1 ∧ t = 2) ∨
      ((N : Int) - t + 2 ≤ ρ ∧ ρ ≤ (N : Int) - 2) ∨ (ρ = (N : Int) - 1 ∧ 3 ≤ t) := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rcases rows with r | r | r | r | r | r | r <;>
    ( (try rw [kX0 t N hN m y ρ (by omega)])
      (try rw [kXp t N hN m y ρ (by omega) (by omega)])
      (try rw [k1p t N hN m y ρ (by omega) (by omega)])
      (try rw [k1N t N hN m y ρ (by omega)])
      (try rw [kGl t N hN m y ρ (by omega) (by omega)])
      (try rw [kGe t N hN m y ρ (by omega)])
      (try rw [kGg t N hN m y ρ (by omega) (by omega)])
      (try rw [kHl t N hN m y ρ (by omega) (by omega)])
      (try rw [kHe t N hN m y ρ (by omega)])
      (try rw [kHg t N hN m y ρ (by omega) (by omega)])
      omega )

private theorem sixB_all (t : Int) (N : Nat) (ht : 2 ≤ t) (htN : t < (N : Int)) (m : Nat) :
    SixB t N m := by
  induction m with
  | zero => exact sixB_zero t N
  | succ m ih => exact sixB_step t N ht htN m ih

/-! ## 5. Case t = N: the patterns S, P, Q, A, B, F with the bounds in a -/

/-- The six claims at level m and at one anchor x (Section 3.1 of the paper, column "n = 1",
    with γ = β + t):
    S: x;  P: x, x+γ;  Q: x, x+γ-1;  A: x, x+1, x+γ;  B: x, x+γ-1, x+γ;  F: x, x+1, x+γ, x+1-γ. -/
def SixAAt (t : Int) (N m : Nat) (x : Num) : Prop :=
  g t N m x ≤ aSeq m ∧
  g t N m x + g t N m (add x (gam t)) ≤ aSeq (m + 1) ∧
  g t N m x + g t N m (sub (add x (gam t)) one) ≤ aSeq m + aPrev2 m ∧
  g t N m x + g t N m (add x one) + g t N m (add x (gam t)) ≤ aSeq (m + 1) + aPrev1 m ∧
  g t N m x + g t N m (sub (add x (gam t)) one) + g t N m (add x (gam t)) ≤
    aSeq (m + 1) + aPrev1 m ∧
  g t N m x + g t N m (add x one) + g t N m (add x (gam t)) +
    g t N m (sub (add x one) (gam t)) ≤ aSeq (m + 2)

/-- The six claims at level m, at every anchor. -/
def SixA (t : Int) (N m : Nat) : Prop := ∀ x : Num, SixAAt t N m x

private theorem sixA_zero (t : Int) (N : Nat) : SixA t N 0 := by
  intro x
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := distinct t x
  exact ⟨ind1 t N _, ind2 t N _ _ d2, ind2 t N _ _ d3, ind3 t N _ _ _ d1 d2 d5,
    ind3 t N _ _ _ d3 d2 d8, ind4 t N _ _ _ _ d1 d2 d4 d5 d6 d7⟩

/-- Induction step for t = N ≥ 2 (tables of Section 3.2 for ρ = 0 and for N = 2; table in the
    proof of Theorem 5.1 for N ≥ 3 and ρ ≥ 1). Each of the 6 × 5 cells is closed by `omega`
    from the claims at level m listed below. -/
private theorem sixA_step (N : Nat) (hN2 : 2 ≤ N) (m : Nat)
    (ih : SixA (N : Int) N m) : SixA (N : Int) N (m + 1) := by
  have hN : 0 < N := by omega
  have hMono : aSeq m ≤ aSeq (m + 1) := aSeq_mono_step m
  have hMono1 : aSeq (m + 1) ≤ aSeq (m + 2) := aSeq_mono_step (m + 1)
  have hQle : aSeq m + aPrev2 m ≤ aSeq (m + 1) := aSeq_Q_le m
  have hAle : aSeq (m + 1) + aPrev1 m ≤ aSeq (m + 2) := aSeq_A_le m
  have hP21 : aPrev2 m ≤ aPrev1 m := aPrev2_le_aPrev1 m
  have e1 : aSeq (m + 1 + 1) = aSeq (m + 2) := rfl
  have e2 : aSeq (m + 1 + 2) = aSeq (m + 2) + aSeq m + aPrev2 m := aSeq_rec3 m
  have e3 : aPrev2 (m + 1) = aPrev1 m := aPrev2_succ m
  have e4 : aPrev1 (m + 1) = aSeq m := rfl
  intro x
  obtain ⟨y, ρ, rfl, h0, h1⟩ := decomp (N : Int) N hN x
  -- the claims at level m, at the anchors y, y + 1, u = y + 1 - γ, y - γ, y - 1 used in the tables
  obtain ⟨hSy, hPy, hQy, hAy, -, hFy⟩ := ih y
  obtain ⟨hSy1, -, -, -, -, -⟩ := ih (add y one)
  obtain ⟨hSu, -, hQu, -, hBu, -⟩ := ih (sub (add y one) (gam (N : Int)))
  obtain ⟨-, -, -, hAyg, -, -⟩ := ih (sub y (gam (N : Int)))
  obtain ⟨-, -, -, -, -, hFy1⟩ := ih (sub y one)
  simp only [e_a1, e_yg1, e_yg2, e_m1, e_m2] at hQy hQu hBu hAyg hFy1
  -- the ranges of ρ
  have rows : ρ = 0 ∨ (ρ = 1 ∧ 3 ≤ N) ∨ (2 ≤ ρ ∧ ρ ≤ (N : Int) - 2) ∨
      (ρ = (N : Int) - 1 ∧ 3 ≤ N) ∨ (ρ = 1 ∧ N = 2) := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rcases rows with r | r | r | r | r <;>
    ( (try rw [kX0 (N : Int) N hN m y ρ (by omega)])
      (try rw [kXp (N : Int) N hN m y ρ (by omega) (by omega)])
      (try rw [k1p (N : Int) N hN m y ρ (by omega) (by omega)])
      (try rw [k1N (N : Int) N hN m y ρ (by omega)])
      (try rw [kGe (N : Int) N hN m y ρ (by omega)])
      (try rw [kGg (N : Int) N hN m y ρ (by omega) (by omega)])
      (try rw [kHl (N : Int) N hN m y ρ (by omega) (by omega)])
      (try rw [kHe (N : Int) N hN m y ρ (by omega)])
      (try rw [kHg (N : Int) N hN m y ρ (by omega) (by omega)])
      (try rw [kFn (N : Int) N hN m y ρ (by omega) (by omega)])
      (try rw [kF0 (N : Int) N hN m y ρ (by omega)])
      omega )

private theorem sixA_all (N : Nat) (hN2 : 2 ≤ N) (m : Nat) : SixA (N : Int) N m := by
  induction m with
  | zero => exact sixA_zero (N : Int) N
  | succ m ih => exact sixA_step N hN2 m ih

/-! ## 6. The number of words of value 0 -/

private theorem g0_ne (t : Int) (N : Nat) (z : Num) (h : z ≠ zero) : g t N 0 z = 0 := by
  rw [g_zero]; simp [h]

private theorem g0_zero (t : Int) (N : Nat) : g t N 0 zero = 1 := by
  rw [g_zero]; simp

/-- For 2 ≤ t < N: the orbit of 0 under digit removal is 0 → {0, γ}, γ → {1}, 1 → {0}
    (blocks 0 and (N)(t)(1)), hence g_k(0) = b_k. -/
theorem zero_count_lt (t : Int) (N : Nat) (ht : 2 ≤ t) (htN : t < (N : Int)) (k : Nat) :
    g t N k zero = bSeq k := by
  have hN : 0 < N := by omega
  have h0 : ∀ j, g t N (j + 1) zero = g t N j zero + g t N j (gam t) := by
    intro j
    have e := g_s0 t N hN j zero 0 rfl
    rw [show step t N zero 0 = zero by simp [step, zero],
      show add zero (gam t) = gam t by simp [add, zero, gam]] at e
    exact e
  have hg : ∀ j, g t N (j + 1) (gam t) = g t N j one := by
    intro j
    have e := g_ltN t N hN j one t (by omega) (by omega)
    rw [show step t N one t = gam t by simp [step, one, gam]] at e
    exact e
  have h1 : ∀ j, g t N (j + 1) one = g t N j zero := by
    intro j
    have e := g_ltN t N hN j zero 1 (by omega) (by omega)
    rw [show step t N zero 1 = one by simp [step, zero, one]] at e
    exact e
  have hg0 : g t N 0 (gam t) = 0 := g0_ne t N _ (by simp [gam, zero, Num.ext_iff])
  have h10 : g t N 0 one = 0 := g0_ne t N _ (by simp [one, zero, Num.ext_iff])
  refine strong_ind (P := fun k => g t N k zero = bSeq k) (fun k ih => ?_) k
  match k with
  | 0 => exact g0_zero t N
  | 1 => rw [h0 0, hg0, g0_zero]; rfl
  | 2 => rw [h0 1, hg 0, h10, ih 1 (by omega)]; rfl
  | m + 3 => rw [h0 (m + 2), hg (m + 1), h1 m, ih (m + 2) (by omega), ih m (by omega)]; rfl

/-- For t = N ≥ 2: the orbit of 0 is 0 → {0, γ}, γ → {1 - γ, 1}, 1 - γ → {γ - 1},
    γ - 1 → {1}, 1 → {0} (blocks 0, (N)(N)(1) and (N)(0)(1)(N-1)(1)), hence g_k(0) = a_k. -/
theorem zero_count_eq (N : Nat) (hN2 : 2 ≤ N) (k : Nat) :
    g (N : Int) N k zero = aSeq k := by
  have hN : 0 < N := by omega
  have h0 : ∀ j, g (N : Int) N (j + 1) zero =
      g (N : Int) N j zero + g (N : Int) N j ⟨(N : Int), 1⟩ := by
    intro j
    have e := g_s0 (N : Int) N hN j zero 0 rfl
    rw [show step (N : Int) N zero 0 = zero by simp [step, zero],
      show add zero (gam (N : Int)) = ⟨(N : Int), 1⟩ by simp [add, zero, gam]] at e
    exact e
  have hg : ∀ j, g (N : Int) N (j + 1) ⟨(N : Int), 1⟩ =
      g (N : Int) N j ⟨1 - (N : Int), -1⟩ + g (N : Int) N j one := by
    intro j
    have e := g_eqN (N : Int) N hN j one (N : Int) rfl
    rw [show step (N : Int) N one (N : Int) = ⟨(N : Int), 1⟩ by simp [step, one],
      show sub one (gam (N : Int)) = ⟨1 - (N : Int), -1⟩ by simp [sub, one, gam]] at e
    exact e
  have hm : ∀ j, g (N : Int) N (j + 1) ⟨1 - (N : Int), -1⟩ =
      g (N : Int) N j ⟨(N : Int) - 1, 1⟩ := by
    intro j
    have e := g_neg (N : Int) N hN j ⟨-1, 0⟩ (1 - (N : Int)) (by omega) (by omega)
    rw [show step (N : Int) N ⟨-1, 0⟩ (1 - (N : Int)) = ⟨1 - (N : Int), -1⟩ by simp [step],
      show add ⟨-1, 0⟩ (gam (N : Int)) = (⟨(N : Int) - 1, 1⟩ : Num) by
        simp only [add, gam, Num.ext_iff]; constructor <;> omega] at e
    exact e
  have hi : ∀ j, g (N : Int) N (j + 1) ⟨(N : Int) - 1, 1⟩ = g (N : Int) N j one := by
    intro j
    have e := g_ltN (N : Int) N hN j one ((N : Int) - 1) (by omega) (by omega)
    rw [show step (N : Int) N one ((N : Int) - 1) = ⟨(N : Int) - 1, 1⟩ by simp [step, one]] at e
    exact e
  have h1 : ∀ j, g (N : Int) N (j + 1) one = g (N : Int) N j zero := by
    intro j
    have e := g_ltN (N : Int) N hN j zero 1 (by omega) (by omega)
    rw [show step (N : Int) N zero 1 = one by simp [step, zero, one]] at e
    exact e
  have z1 : g (N : Int) N 0 ⟨(N : Int), 1⟩ = 0 := g0_ne _ N _ (by simp [zero, Num.ext_iff])
  have z2 : g (N : Int) N 0 ⟨1 - (N : Int), -1⟩ = 0 := g0_ne _ N _ (by simp [zero, Num.ext_iff])
  have z3 : g (N : Int) N 0 ⟨(N : Int) - 1, 1⟩ = 0 := g0_ne _ N _ (by simp [zero, Num.ext_iff])
  have z4 : g (N : Int) N 0 one = 0 := g0_ne _ N _ (by simp [one, zero, Num.ext_iff])
  have z0 : g (N : Int) N 0 zero = 1 := g0_zero _ N
  refine strong_ind (P := fun k => g (N : Int) N k zero = aSeq k) (fun k ih => ?_) k
  match k with
  | 0 => exact z0
  | 1 => rw [h0 0, z1, z0]; rfl
  | 2 => rw [h0 1, h0 0, hg 0, z1, z2, z4, z0]; rfl
  | 3 => rw [h0 2, ih 2 (by omega), hg 1, hm 0, h1 0, z3, z0]; rfl
  | 4 => rw [h0 3, ih 3 (by omega), hg 2, hm 1, hi 0, h1 1, ih 1 (by omega), z4]; rfl
  | j + 5 =>
    rw [h0 (j + 4), hg (j + 3), hm (j + 2), hi (j + 1), h1 j, h1 (j + 2)]
    rw [ih (j + 4) (by omega), ih (j + 2) (by omega), ih j (by omega)]
    show _ = aSeq (j + 4) + aSeq (j + 2) + aSeq j
    omega

/-! ## 7. Theorem 5.1 -/

/-- Theorem 5.1, value at 0: for 2 ≤ t ≤ N, the number of words of length k and value 0 is
    b_k if t < N and a_k if t = N. -/
theorem quadratic_zero_count (t : Int) (N : Nat) (ht : 2 ≤ t) (htN : t ≤ (N : Int)) (k : Nat) :
    g t N k zero = if t < (N : Int) then bSeq k else aSeq k := by
  by_cases h : t < (N : Int)
  · simp only [h, ↓reduceIte]; exact zero_count_lt t N ht h k
  · simp only [h, ↓reduceIte]
    have hEq : t = (N : Int) := by omega
    subst hEq
    exact zero_count_eq N (by omega) k

/-- Theorem 5.1, maximality: for 2 ≤ t ≤ N, every k and every number z = u + vβ,
    g_k(z) ≤ g_k(0). -/
theorem quadratic_max_multiplicity (t : Int) (N : Nat) (ht : 2 ≤ t) (htN : t ≤ (N : Int))
    (k : Nat) (z : Num) : g t N k z ≤ g t N k zero := by
  by_cases h : t < (N : Int)
  · rw [zero_count_lt t N ht h k]; exact (sixB_all t N ht h k z).1
  · have hEq : t = (N : Int) := by omega
    subst hEq
    rw [zero_count_eq N (by omega) k]; exact (sixA_all N (by omega) k z).1

/-- Theorem 5.1 (both parts): for integers 2 ≤ t ≤ N, the digits 0, ..., N and every k, no
    number u + vβ has more words of length k than 0, which has b_k of them if t < N and a_k
    if t = N. -/
theorem quadratic_main (t : Int) (N : Nat) (ht : 2 ≤ t) (htN : t ≤ (N : Int)) (k : Nat) :
    (∀ z : Num, g t N k z ≤ g t N k zero) ∧
    g t N k zero = if t < (N : Int) then bSeq k else aSeq k :=
  ⟨quadratic_max_multiplicity t N ht htN k, quadratic_zero_count t N ht htN k⟩

/-- The condition t ≥ 2 cannot be dropped (end of Section 5): for t = 1, N = 2 the number 2
    has 5 words of length 5 and 0 has only b_5 = 4. -/
theorem counterexample_t1 : g 1 2 5 ⟨2, 0⟩ = 5 ∧ g 1 2 5 zero = 4 := by decide

/-! ## 8. Words of value 0 are the concatenations of blocks (Proposition 2.2, general form) -/

/-- A word over the digits {0, ..., N}. -/
def IsWord (N : Nat) (w : List Nat) : Prop := ∀ d ∈ w, d ≤ N

/-- The blocks: 0 and (N)(t)(1) if t < N;  0, (N)(N)(1) and (N)(0)(1)(N-1)(1) if t = N. -/
def blocks (t : Int) (N : Nat) : List (List Nat) :=
  if t < (N : Int) then [[0], [N, t.toNat, 1]] else [[0], [N, N, 1], [N, 0, 1, N - 1, 1]]

theorem mem_words (N : Nat) : ∀ (k : Nat) (w : List Nat),
    w ∈ words N k ↔ w.length = k ∧ IsWord N w := by
  intro k
  induction k with
  | zero =>
    intro w
    cases w with
    | nil => simp [words, IsWord]
    | cons d ds => simp [words]
  | succ k ih =>
    intro w
    cases w with
    | nil => simp [words]
    | cons d ds =>
      simp only [words, List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq,
        List.length_cons, Nat.add_right_cancel_iff, IsWord, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨d', hd', v, hv, rfl, rfl⟩
        have := (ih v).mp hv
        exact ⟨this.1, by omega, this.2⟩
      · rintro ⟨hl, hd, hds⟩
        exact ⟨d, by omega, ds, (ih ds).mpr ⟨hl, hds⟩, rfl, rfl⟩

private theorem mul_small (N c e : Int) (hN : 0 < N) (h : N * c = e) (h1 : -(2 * N) < e)
    (h2 : e < 2 * N) : (c = -1 ∧ e = -N) ∨ (c = 0 ∧ e = 0) ∨ (c = 1 ∧ e = N) := by
  have hc : c ≤ -2 ∨ c = -1 ∨ c = 0 ∨ c = 1 ∨ 2 ≤ c := by omega
  rcases hc with hc | hc | hc | hc | hc
  · have := Int.mul_le_mul_of_nonneg_left hc (Int.le_of_lt hN)
    omega
  · subst hc; omega
  · subst hc; omega
  · subst hc; omega
  · have := Int.mul_le_mul_of_nonneg_left hc (Int.le_of_lt hN)
    omega

/-- Removing the first digit of a nonempty word of value s + cβ with -N < s ≤ N:
    the digit is s, s + N or s - N, and the value of the rest follows. -/
private theorem peel (t : Int) (N : Nat) (hN : 0 < N) (w : List Nat) (hw : IsWord N w)
    (s c : Int) (hs1 : -(N : Int) < s) (hs2 : s ≤ (N : Int)) (hne : ¬(s = 0 ∧ c = 0))
    (h : eval t N w = ⟨s, c⟩) :
    ∃ d ds, w = d :: ds ∧ IsWord N ds ∧
      (((d : Int) = s ∧ eval t N ds = ⟨c, 0⟩) ∨
       ((d : Int) = s + (N : Int) ∧ eval t N ds = ⟨c + t, 1⟩) ∨
       ((d : Int) = s - (N : Int) ∧ eval t N ds = ⟨c - t, -1⟩)) := by
  cases w with
  | nil =>
    simp only [eval, zero, Num.ext_iff] at h
    exact absurd ⟨h.1.symm, h.2.symm⟩ hne
  | cons d ds =>
    have hd : d ≤ N := hw d (by simp)
    have hds : IsWord N ds := fun x hx => hw x (by simp [hx])
    refine ⟨d, ds, rfl, hds, ?_⟩
    rw [eval_cons] at h
    generalize eval t N ds = e at h
    cases e with | mk e1 e2 =>
    simp only [step, Num.ext_iff] at h ⊢
    obtain ⟨h1, h2⟩ := h
    have hNpos : (0 : Int) < (N : Int) := by omega
    rcases mul_small (N : Int) e2 ((d : Int) - s) hNpos (by omega) (by omega) (by omega) with
      ⟨hc, he⟩ | ⟨hc, he⟩ | ⟨hc, he⟩
    · subst hc; right; right
      rw [Int.mul_neg, Int.mul_one] at h2; omega
    · subst hc; left
      rw [Int.mul_zero] at h2; omega
    · subst hc; right; left
      rw [Int.mul_one] at h2; omega

private theorem isWord_tail {N : Nat} {d : Nat} {ds : List Nat} (h : IsWord N (d :: ds)) :
    IsWord N ds := fun x hx => h x (by simp [hx])

/-- A word of value 0 is a concatenation of blocks. -/
private theorem zero_word_blocks_fwd (t : Int) (N : Nat) (ht : 2 ≤ t) (htN : t ≤ (N : Int)) :
    ∀ (n : Nat) (w : List Nat), w.length = n → IsWord N w → eval t N w = zero →
      ∃ bs : List (List Nat), (∀ b ∈ bs, b ∈ blocks t N) ∧ bs.flatten = w := by
  have hN : 0 < N := by omega
  intro n
  refine strong_ind (P := fun n => ∀ (w : List Nat), w.length = n → IsWord N w →
    eval t N w = zero → ∃ bs : List (List Nat), (∀ b ∈ bs, b ∈ blocks t N) ∧ bs.flatten = w)
    (fun n ih => ?_) n
  intro w hlen hw hval
  cases w with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons d1 w1 =>
    have hd1 : d1 ≤ N := hw d1 (by simp)
    have hw1 : IsWord N w1 := isWord_tail hw
    rw [eval_cons] at hval
    generalize he : eval t N w1 = e at hval
    cases e with | mk e1 e2 =>
    simp only [step, zero, Num.ext_iff] at hval
    obtain ⟨h1, h2⟩ := hval
    have hNpos : (0 : Int) < (N : Int) := by omega
    rcases mul_small (N : Int) e2 (d1 : Int) hNpos (by omega) (by omega) (by omega) with
      ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩
    · omega
    · -- first digit 0, the rest has value 0
      subst hc
      rw [Int.mul_zero] at h2
      have he1 : e1 = 0 := by omega
      subst he1
      have hd0 : d1 = 0 := by omega
      subst hd0
      obtain ⟨bs, hbs, hfl⟩ := ih w1.length (by simp at hlen; omega) w1 rfl hw1 he
      refine ⟨[0] :: bs, ?_, by simp [hfl]⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · unfold blocks; split <;> simp
      · exact hbs b hb
    · -- first digit N, the rest has value γ = t + β
      subst hc
      rw [Int.mul_one] at h2
      have he1 : e1 = t := by omega
      subst he1
      have hdN : d1 = N := by omega
      subst hdN
      by_cases hlt : e1 < (d1 : Int)
      · -- t < N: the digits t and 1 are forced
        obtain ⟨d2, w2, rfl, hw2, hc2⟩ := peel e1 d1 hN w1 hw1 e1 1 (by omega) (by omega)
          (by omega) he
        have hd2 : d2 ≤ d1 := hw1 d2 (by simp)
        rcases hc2 with ⟨hd, he2⟩ | ⟨hd, he2⟩ | ⟨hd, he2⟩
        · obtain ⟨d3, w3, rfl, hw3, hc3⟩ := peel e1 d1 hN w2 hw2 1 0 (by omega) (by omega)
            (by omega) he2
          have hd3 : d3 ≤ d1 := hw2 d3 (by simp)
          rcases hc3 with ⟨hd', he3⟩ | ⟨hd', he3⟩ | ⟨hd', he3⟩
          · obtain ⟨bs, hbs, hfl⟩ := ih w3.length (by simp at hlen; omega) w3 rfl hw3 he3
            have e2' : d2 = e1.toNat := by omega
            have e3' : d3 = 1 := by omega
            subst e2' e3'
            refine ⟨[d1, e1.toNat, 1] :: bs, ?_, by simp [hfl]⟩
            intro b hb
            rcases List.mem_cons.mp hb with rfl | hb
            · unfold blocks; simp [hlt]
            · exact hbs b hb
          · omega
          · omega
        · omega
        · omega
      · -- t = N: second digit N (block (N)(N)(1)) or 0 (block (N)(0)(1)(N-1)(1))
        have hEq : e1 = (d1 : Int) := by omega
        subst hEq
        obtain ⟨d2, w2, rfl, hw2, hc2⟩ := peel (d1 : Int) d1 hN w1 hw1 (d1 : Int) 1 (by omega)
          (by omega) (by omega) he
        have hd2 : d2 ≤ d1 := hw1 d2 (by simp)
        rcases hc2 with ⟨hd, he2⟩ | ⟨hd, he2⟩ | ⟨hd, he2⟩
        · obtain ⟨d3, w3, rfl, hw3, hc3⟩ := peel (d1 : Int) d1 hN w2 hw2 1 0 (by omega)
            (by omega) (by omega) he2
          have hd3 : d3 ≤ d1 := hw2 d3 (by simp)
          rcases hc3 with ⟨hd', he3⟩ | ⟨hd', he3⟩ | ⟨hd', he3⟩
          · obtain ⟨bs, hbs, hfl⟩ := ih w3.length (by simp at hlen; omega) w3 rfl hw3 he3
            have e2' : d2 = d1 := by omega
            have e3' : d3 = 1 := by omega
            subst e2' e3'
            refine ⟨[d2, d2, 1] :: bs, ?_, by simp [hfl]⟩
            intro b hb
            rcases List.mem_cons.mp hb with rfl | hb
            · unfold blocks; simp
            · exact hbs b hb
          · omega
          · omega
        · omega
        · -- second digit 0, the rest has value 1 - γ = (1 - N) - β
          obtain ⟨d3, w3, rfl, hw3, hc3⟩ := peel (d1 : Int) d1 hN w2 hw2 (1 - (d1 : Int)) (-1)
            (by omega) (by omega) (by omega) he2
          have hd3 : d3 ≤ d1 := hw2 d3 (by simp)
          rcases hc3 with ⟨hd', he3⟩ | ⟨hd', he3⟩ | ⟨hd', he3⟩
          · omega
          · rw [show (-1 : Int) + (d1 : Int) = (d1 : Int) - 1 by omega] at he3
            obtain ⟨d4, w4, rfl, hw4, hc4⟩ := peel (d1 : Int) d1 hN w3 hw3 ((d1 : Int) - 1) 1
              (by omega) (by omega) (by omega) he3
            have hd4 : d4 ≤ d1 := hw3 d4 (by simp)
            rcases hc4 with ⟨hd'', he4⟩ | ⟨hd'', he4⟩ | ⟨hd'', he4⟩
            · obtain ⟨d5, w5, rfl, hw5, hc5⟩ := peel (d1 : Int) d1 hN w4 hw4 1 0 (by omega)
                (by omega) (by omega) he4
              have hd5 : d5 ≤ d1 := hw4 d5 (by simp)
              rcases hc5 with ⟨hd5', he5⟩ | ⟨hd5', he5⟩ | ⟨hd5', he5⟩
              · obtain ⟨bs, hbs, hfl⟩ := ih w5.length (by simp at hlen; omega) w5 rfl hw5 he5
                have e2' : d2 = 0 := by omega
                have e3' : d3 = 1 := by omega
                have e4' : d4 = d1 - 1 := by omega
                have e5' : d5 = 1 := by omega
                subst e2' e3' e4' e5'
                refine ⟨[d1, 0, 1, d1 - 1, 1] :: bs, ?_, by simp [hfl]⟩
                intro b hb
                rcases List.mem_cons.mp hb with rfl | hb
                · unfold blocks; simp
                · exact hbs b hb
              · omega
              · omega
            · omega
            · omega
          · omega

/-- Each block is a word of value 0 in front of a word of value 0. -/
private theorem block_eval (t : Int) (N : Nat) (ht : 2 ≤ t) (htN : t ≤ (N : Int))
    (b : List Nat) (hb : b ∈ blocks t N) (w : List Nat) (hw : IsWord N w)
    (hval : eval t N w = zero) : IsWord N (b ++ w) ∧ eval t N (b ++ w) = zero := by
  have s1 : step t N zero ((1 : Nat) : Int) = ⟨1, 0⟩ := by simp [step, zero]
  unfold blocks at hb
  by_cases hlt : t < (N : Int)
  · simp only [hlt, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · refine ⟨?_, ?_⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · omega
        · exact hw d hd
      · simp [eval_cons, hval, step, zero]
    · refine ⟨?_, ?_⟩
      · intro d hd
        simp only [List.cons_append, List.nil_append, List.mem_cons] at hd
        rcases hd with rfl | rfl | rfl | hd
        · omega
        · omega
        · omega
        · exact hw d hd
      · have s2 : step t N ⟨1, 0⟩ ((t.toNat : Nat) : Int) = ⟨t, 1⟩ := by
          simp only [step, Num.ext_iff, Int.mul_zero]; constructor <;> omega
        have s3 : step t N ⟨t, 1⟩ (N : Int) = zero := by
          simp only [step, zero, Num.ext_iff, Int.mul_one]; constructor <;> omega
        simp only [List.cons_append, List.nil_append, eval_cons, hval, s1, s2, s3]
  · have hEq : t = (N : Int) := by omega
    subst hEq
    simp only [hlt, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · refine ⟨?_, ?_⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · omega
        · exact hw d hd
      · simp [eval_cons, hval, step, zero]
    · refine ⟨?_, ?_⟩
      · intro d hd
        simp only [List.cons_append, List.nil_append, List.mem_cons] at hd
        rcases hd with rfl | rfl | rfl | hd
        · omega
        · omega
        · omega
        · exact hw d hd
      · have s2 : step (N : Int) N ⟨1, 0⟩ (N : Int) = ⟨(N : Int), 1⟩ := by
          simp only [step, Num.ext_iff, Int.mul_zero]; constructor <;> omega
        have s3 : step (N : Int) N ⟨(N : Int), 1⟩ (N : Int) = zero := by
          simp only [step, zero, Num.ext_iff, Int.mul_one]; constructor <;> omega
        simp only [List.cons_append, List.nil_append, eval_cons, hval, s1, s2, s3]
    · refine ⟨?_, ?_⟩
      · intro d hd
        simp only [List.cons_append, List.nil_append, List.mem_cons] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | hd
        · omega
        · omega
        · omega
        · omega
        · omega
        · exact hw d hd
      · have s2 : step (N : Int) N ⟨1, 0⟩ ((N - 1 : Nat) : Int) = ⟨(N : Int) - 1, 1⟩ := by
          simp only [step, Num.ext_iff, Int.mul_zero]; constructor <;> omega
        have s3 : step (N : Int) N ⟨(N : Int) - 1, 1⟩ ((1 : Nat) : Int) =
            ⟨1 - (N : Int), -1⟩ := by
          simp only [step, Num.ext_iff, Int.mul_one]; constructor <;> omega
        have s4 : step (N : Int) N ⟨1 - (N : Int), -1⟩ ((0 : Nat) : Int) = ⟨(N : Int), 1⟩ := by
          simp only [step, Num.ext_iff, Int.mul_neg, Int.mul_one]; constructor <;> omega
        have s5 : step (N : Int) N ⟨(N : Int), 1⟩ (N : Int) = zero := by
          simp only [step, zero, Num.ext_iff, Int.mul_one]; constructor <;> omega
        simp only [List.cons_append, List.nil_append, eval_cons, hval, s1, s2, s3, s4, s5]

/-- A concatenation of blocks is a word of value 0. -/
private theorem zero_word_blocks_bwd (t : Int) (N : Nat) (ht : 2 ≤ t) (htN : t ≤ (N : Int)) :
    ∀ bs : List (List Nat), (∀ b ∈ bs, b ∈ blocks t N) →
      IsWord N bs.flatten ∧ eval t N bs.flatten = zero := by
  intro bs
  induction bs with
  | nil => intro _; exact ⟨fun d hd => by simp at hd, rfl⟩
  | cons b bs ih =>
    intro h
    obtain ⟨hw, hv⟩ := ih (fun c hc => h c (by simp [hc]))
    rw [List.flatten_cons]
    exact block_eval t N ht htN b (h b (by simp)) _ hw hv

/-- No block is the beginning of another one. -/
private theorem block_prefix_free (t : Int) (N : Nat) (ht : 2 ≤ t) (htN : t ≤ (N : Int))
    (b b' : List Nat) (hb : b ∈ blocks t N) (hb' : b' ∈ blocks t N) (F F' : List Nat)
    (h : b ++ F = b' ++ F') : b = b' := by
  unfold blocks at hb hb'
  by_cases hlt : t < (N : Int)
  · simp only [hlt, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hb hb'
    rcases hb with rfl | rfl <;> rcases hb' with rfl | rfl <;>
      first
        | rfl
        | (exfalso
           simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
           omega)
  · simp only [hlt, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hb hb'
    rcases hb with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;>
      first
        | rfl
        | (exfalso
           simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
           omega)

/-- Proposition 2.2 (general form), existence: for 2 ≤ t ≤ N, the words of value 0 are exactly
    the concatenations of blocks. -/
theorem zero_words_are_block_words (t : Int) (N : Nat) (ht : 2 ≤ t) (htN : t ≤ (N : Int))
    (w : List Nat) :
    (IsWord N w ∧ eval t N w = zero) ↔
      ∃ bs : List (List Nat), (∀ b ∈ bs, b ∈ blocks t N) ∧ bs.flatten = w := by
  constructor
  · rintro ⟨hw, hv⟩
    exact zero_word_blocks_fwd t N ht htN w.length w rfl hw hv
  · rintro ⟨bs, hbs, rfl⟩
    exact zero_word_blocks_bwd t N ht htN bs hbs

/-- Proposition 2.2 (general form), uniqueness: a word splits into blocks in at most one way. -/
theorem block_splitting_unique (t : Int) (N : Nat) (ht : 2 ≤ t) (htN : t ≤ (N : Int)) :
    ∀ bs bs' : List (List Nat), (∀ b ∈ bs, b ∈ blocks t N) → (∀ b ∈ bs', b ∈ blocks t N) →
      bs.flatten = bs'.flatten → bs = bs' := by
  have hne : ∀ b ∈ blocks t N, b ≠ [] := by
    intro b hb
    unfold blocks at hb
    split at hb <;> simp at hb <;> rcases hb with rfl | rfl | rfl <;> simp
  intro bs
  induction bs with
  | nil =>
    intro bs' _ h' h
    cases bs' with
    | nil => rfl
    | cons b' bs' =>
      exfalso
      have hb' := hne b' (h' b' (by simp))
      simp only [List.flatten_nil, List.flatten_cons] at h
      cases b' with
      | nil => exact hb' rfl
      | cons _ _ => simp at h
  | cons b bs ih =>
    intro bs' hbs h' h
    cases bs' with
    | nil =>
      exfalso
      have hb := hne b (hbs b (by simp))
      simp only [List.flatten_nil, List.flatten_cons] at h
      cases b with
      | nil => exact hb rfl
      | cons _ _ => simp at h
    | cons b' bs' =>
      simp only [List.flatten_cons] at h
      have hEq := block_prefix_free t N ht htN b b' (hbs b (by simp)) (h' b' (by simp)) _ _ h
      subst hEq
      have hrest := List.append_cancel_left h
      rw [ih bs' (fun c hc => hbs c (by simp [hc])) (fun c hc => h' c (by simp [hc])) hrest]

/-- Proposition 2.2 in terms of the list `words N k` that defines g: the words of length k and
    value 0 are exactly the concatenations of blocks of total length k. -/
theorem zero_words_of_length (t : Int) (N : Nat) (ht : 2 ≤ t) (htN : t ≤ (N : Int))
    (k : Nat) (w : List Nat) :
    (w ∈ words N k ∧ eval t N w = zero) ↔
      ∃ bs : List (List Nat), (∀ b ∈ bs, b ∈ blocks t N) ∧ bs.flatten = w ∧ w.length = k := by
  rw [mem_words]
  constructor
  · rintro ⟨⟨hl, hw⟩, hv⟩
    obtain ⟨bs, hbs, hfl⟩ := (zero_words_are_block_words t N ht htN w).mp ⟨hw, hv⟩
    exact ⟨bs, hbs, hfl, hl⟩
  · rintro ⟨bs, hbs, hfl, hl⟩
    obtain ⟨hw, hv⟩ := (zero_words_are_block_words t N ht htN w).mpr ⟨bs, hbs, hfl⟩
    exact ⟨⟨hl, hw⟩, hv⟩

/-! ## 9. The bases β and -β (Proposition 5.2)

`-β` is a root of x² - tx + N, so the numbers u + v(-β) are modelled by `eval (-t) N` and
`g (-t) N`; the number u + v(-β) is the number u - vβ, which is `conj ⟨u, v⟩` in the basis
(1, β). -/

/-- u + v(-β) ↦ u - vβ. -/
def conj (z : Num) : Num := ⟨z.re, -z.co⟩

/-- `flip N false` replaces the digits d_j with j odd by N - d_j; `flip N true` those with
    j even. -/
def flip (N : Nat) : Bool → List Nat → List Nat
  | _, [] => []
  | true, d :: w => (N - d) :: flip N false w
  | false, d :: w => d :: flip N true w

/-- `shift t N false k` = N·C_k with C_k = Σ β^j over the odd j < k;
    `shift t N true k` = N·D_k with D_k = Σ β^j over the even j < k. -/
def shift (t : Int) (N : Nat) : Bool → Nat → Num
  | _, 0 => zero
  | true, k + 1 => step t N (shift t N false k) (N : Int)
  | false, k + 1 => step t N (shift t N true k) 0

/-- Value in base -β against value in base β after flipping the odd (resp. even) digits. -/
private theorem eval_neg (t : Int) (N : Nat) : ∀ w : List Nat, IsWord N w →
    eval (-t) N w = conj (sub (eval t N (flip N false w)) (shift t N false w.length)) ∧
    eval (-t) N w = conj (sub (shift t N true w.length) (eval t N (flip N true w))) := by
  intro w
  induction w with
  | nil => intro _; exact ⟨rfl, rfl⟩
  | cons d v ih =>
    intro hw
    have hd : d ≤ N := hw d (by simp)
    obtain ⟨hA, hB⟩ := ih (isWord_tail hw)
    constructor
    · rw [eval_cons, hB]
      simp only [flip, List.length_cons, shift, eval_cons]
      generalize eval t N (flip N true v) = E
      generalize shift t N true v.length = S
      cases E; cases S
      simp only [step, sub, conj, Num.ext_iff, Int.mul_neg, Int.neg_mul, Int.mul_sub]
      constructor <;> omega
    · rw [eval_cons, hA]
      simp only [flip, List.length_cons, shift, eval_cons]
      generalize eval t N (flip N false v) = E
      generalize shift t N false v.length = S
      cases E; cases S
      simp only [step, sub, conj, Num.ext_iff, Int.mul_neg, Int.neg_mul, Int.mul_sub]
      constructor <;> omega

private theorem range_rev_perm : ∀ n : Nat,
    ((List.range (n + 1)).map (fun d => n - d)).Perm (List.range (n + 1)) := by
  intro n
  induction n with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    have h1 : (List.range (n + 1 + 1)).map (fun d => n + 1 - d) =
        (n + 1) :: (List.range (n + 1)).map (fun d => n - d) := by
      rw [List.range_succ_eq_map (n := n + 1)]
      simp only [List.map_cons, List.map_map, Nat.sub_zero, List.cons.injEq, true_and]
      apply List.map_congr_left
      intro d _
      simp only [Function.comp_def]
      omega
    rw [h1, List.range_succ (n := n + 1)]
    exact (List.Perm.cons _ ih).trans (List.perm_append_singleton _ _).symm

private theorem flatMap_perm_congr {α β : Type} (f h : α → List β) :
    ∀ l : List α, (∀ a ∈ l, (f a).Perm (h a)) → (l.flatMap f).Perm (l.flatMap h) := by
  intro l
  induction l with
  | nil => intro _; exact List.Perm.refl _
  | cons a as ih =>
    intro hl
    simp only [List.flatMap_cons]
    exact (hl a (by simp)).append (ih (fun x hx => hl x (by simp [hx])))

/-- Flipping digits permutes the list of all words of length k. -/
private theorem flip_perm (N : Nat) : ∀ (k : Nat) (b : Bool),
    ((words N k).map (flip N b)).Perm (words N k) := by
  intro k
  induction k with
  | zero => intro b; cases b <;> exact List.Perm.refl _
  | succ k ih =>
    intro b
    simp only [words, List.map_flatMap, List.map_map]
    cases b with
    | false =>
      apply flatMap_perm_congr
      intro d _
      have : (words N k).map (flip N false ∘ fun x => d :: x) =
          ((words N k).map (flip N true)).map (d :: ·) := by
        rw [List.map_map]; rfl
      rw [this]
      exact (ih true).map _
    | true =>
      have h1 : ((List.range (N + 1)).flatMap fun d =>
            (words N k).map (flip N true ∘ fun x => d :: x)).Perm
          ((List.range (N + 1)).flatMap fun d => (words N k).map ((N - d) :: ·)) := by
        apply flatMap_perm_congr
        intro d _
        have : (words N k).map (flip N true ∘ fun x => d :: x) =
            ((words N k).map (flip N false)).map ((N - d) :: ·) := by
          rw [List.map_map]; rfl
        rw [this]
        exact (ih false).map _
      have h2 : ((List.range (N + 1)).flatMap fun d => (words N k).map ((N - d) :: ·)) =
          ((List.range (N + 1)).map (fun d => N - d)).flatMap
            (fun d => (words N k).map (d :: ·)) := by
        rw [List.flatMap_map]
      exact h1.trans (h2 ▸ (range_rev_perm N).flatMap_right _)

/-- Proposition 5.2, exact form: g^{(-β)}_k(z) = g^{(β)}_k(z + N C_k), where z = u + v(-β) is
    read as u - vβ (`conj z`) and N C_k = `shift t N false k`. No hypothesis on t and N. -/
theorem neg_base_count (t : Int) (N k : Nat) (z : Num) :
    g (-t) N k z = g t N k (add (conj z) (shift t N false k)) := by
  unfold g
  have h1 : (words N k).filter (fun w => eval (-t) N w == z) =
      (words N k).filter
        ((fun v => eval t N v == add (conj z) (shift t N false k)) ∘ flip N false) := by
    apply List.filter_congr
    intro w hw
    obtain ⟨hl, hW⟩ := (mem_words N k w).mp hw
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_def, beq_iff_eq]
    rw [(eval_neg t N w hW).1, hl]
    generalize eval t N (flip N false w) = E
    generalize shift t N false k = S
    cases E; cases S; cases z
    simp only [conj, sub, add, Num.ext_iff]
    omega
  rw [h1, ← List.length_map (f := flip N false), ← List.filter_map]
  exact ((flip_perm N k false).filter _).length_eq

private theorem conj_shift_cancel (z S : Num) : add (conj (conj (sub z S))) S = z := by
  cases z; cases S; simp only [conj, sub, add, Num.ext_iff]; constructor <;> omega

/-- Proposition 5.2: a bound holds for all values in base -β iff it holds in base β. -/
theorem neg_base_bound_iff (t : Int) (N k M : Nat) :
    (∀ z, g (-t) N k z ≤ M) ↔ (∀ z, g t N k z ≤ M) := by
  constructor
  · intro h z
    have h' := h (conj (sub z (shift t N false k)))
    rw [neg_base_count, conj_shift_cancel] at h'
    exact h'
  · intro h z
    rw [neg_base_count]; exact h _

/-- Proposition 5.2: a count is reached in base -β iff it is reached in base β. Together with
    `neg_base_bound_iff`: the largest number of words of length k with the same value is the
    same in the two bases. -/
theorem neg_base_attained_iff (t : Int) (N k M : Nat) :
    (∃ z, g (-t) N k z = M) ↔ (∃ z, g t N k z = M) := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨_, by rw [← neg_base_count]; exact hz⟩
  · rintro ⟨z, hz⟩
    exact ⟨conj (sub z (shift t N false k)), by rw [neg_base_count, conj_shift_cancel]; exact hz⟩

/-- Theorem 5.1 and Proposition 5.2 together: for 2 ≤ t ≤ N, in the base -β (a root of
    x² - tx + N) the largest number of words of length k with the same value is again b_k
    (if t < N) or a_k (if t = N), and it is reached. -/
theorem neg_quadratic_max (t : Int) (N : Nat) (ht : 2 ≤ t) (htN : t ≤ (N : Int)) (k : Nat) :
    (∀ z, g (-t) N k z ≤ (if t < (N : Int) then bSeq k else aSeq k)) ∧
    (∃ z, g (-t) N k z = (if t < (N : Int) then bSeq k else aSeq k)) := by
  rw [← quadratic_zero_count t N ht htN k]
  exact ⟨(neg_base_bound_iff t N k _).mpr (quadratic_max_multiplicity t N ht htN k),
    (neg_base_attained_iff t N k _).mpr ⟨zero, rfl⟩⟩

/-! ## 10. Back to the Gaussian bases ±n ± i (Theorem 1.1 and the end of Proposition 5.2)

Here the numbers are genuine Gaussian integers a + bi, the base is p + qi with q = ±1, and the
multiplication is the complex one. The base p + qi is a root of x² - 2px + (p² + 1), and
u + v(p + qi) = (u + pv) + (qv)i is a bijection from pairs (u, v) to Gaussian integers; so the
counts are those of the model with t = -2p, N = p² + 1. -/

structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

/-- Value of a word in base p + qi: Σ d_j (p + qi)^j, by Horner with the complex product. -/
def gaussEval (p q : Int) : List Nat → GaussInt
  | [] => ⟨0, 0⟩
  | d :: ds =>
    ⟨(d : Int) + (p * (gaussEval p q ds).re - q * (gaussEval p q ds).im),
      p * (gaussEval p q ds).im + q * (gaussEval p q ds).re⟩

/-- Number of words of length k over {0, ..., N} with value z in base p + qi. -/
def gaussCount (p q : Int) (N k : Nat) (z : GaussInt) : Nat :=
  ((words N k).filter (fun w => gaussEval p q w == z)).length

/-- u + vβ ↦ u + v(p + qi). -/
def toGauss (p q : Int) (a : Num) : GaussInt := ⟨a.re + p * a.co, q * a.co⟩

/-- Its inverse when q = ±1. -/
def ofGauss (p q : Int) (z : GaussInt) : Num := ⟨z.re - p * (q * z.im), q * z.im⟩

private theorem toGauss_eq_iff (p q : Int) (hq : q = 1 ∨ q = -1) (e : Num) (z : GaussInt) :
    toGauss p q e = z ↔ e = ofGauss p q z := by
  cases e with | mk e1 e2 =>
  cases z with | mk z1 z2 =>
  simp only [toGauss, ofGauss, GaussInt.mk.injEq, Num.mk.injEq]
  rcases hq with rfl | rfl
  · simp only [Int.one_mul]
    constructor
    · rintro ⟨h1, rfl⟩; exact ⟨by omega, rfl⟩
    · rintro ⟨h1, rfl⟩; exact ⟨by omega, rfl⟩
  · simp only [Int.neg_mul, Int.one_mul]
    constructor
    · rintro ⟨h1, rfl⟩; rw [Int.neg_neg]; exact ⟨by omega, rfl⟩
    · rintro ⟨h1, rfl⟩; exact ⟨by omega, by omega⟩

private theorem gaussEval_eq (p q t : Int) (N : Nat) (hq : q = 1 ∨ q = -1)
    (ht : t = -(2 * p)) (hN : (N : Int) = p * p + 1) :
    ∀ w : List Nat, gaussEval p q w = toGauss p q (eval t N w) := by
  have ht' : t = -(p + p) := by omega
  subst ht'
  intro w
  induction w with
  | nil => simp [gaussEval, eval, toGauss, zero]
  | cons d ds ih =>
    rw [eval_cons, gaussEval, ih]
    generalize eval (-(p + p)) N ds = e
    cases e with | mk e1 e2 =>
    simp only [toGauss, step, GaussInt.mk.injEq, hN]
    rcases hq with rfl | rfl
    · simp only [Int.one_mul, Int.mul_add, Int.add_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg,
        Int.mul_assoc]
      constructor <;> omega
    · simp only [Int.one_mul, Int.mul_add, Int.add_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg,
        Int.neg_neg, Int.mul_assoc]
      constructor <;> omega

/-- The count in the Gaussian base p + qi (q = ±1) is the count in the model with t = -2p,
    N = p² + 1. -/
theorem gaussCount_eq (p q t : Int) (N : Nat) (hq : q = 1 ∨ q = -1)
    (ht : t = -(2 * p)) (hN : (N : Int) = p * p + 1) (k : Nat) (z : GaussInt) :
    gaussCount p q N k z = g t N k (ofGauss p q z) := by
  unfold gaussCount g
  congr 1
  apply List.filter_congr
  intro w _
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  rw [gaussEval_eq p q t N hq ht hN w]
  exact toGauss_eq_iff p q hq _ _

private theorem two_n_le (n : Nat) (hn : 1 ≤ n) : 2 * n ≤ n * n + 1 := by
  by_cases h : n = 1
  · subst h; decide
  · have h2 : 2 ≤ n := by omega
    have := Nat.mul_le_mul_right n h2
    omega

private theorem two_n_lt_iff (n : Nat) (hn : 1 ≤ n) :
    (2 * (n : Int) < ((n * n + 1 : Nat) : Int)) ↔ ¬ n = 1 := by
  by_cases h : n = 1
  · subst h; decide
  · have h2 : 2 ≤ n := by omega
    have := Nat.mul_le_mul_right n h2
    constructor
    · intro _; exact h
    · intro _; omega

private theorem ofGauss_zero (p q : Int) : ofGauss p q ⟨0, 0⟩ = zero := by
  simp [ofGauss, zero]

/-- Theorem 1.1, value at 0, for the bases -n + i and -n - i (n ≥ 1, digits 0, ..., n² + 1):
    a_k words if n = 1, b_k words if n ≥ 2. -/
theorem gaussian_zero_count (n : Nat) (hn : 1 ≤ n) (q : Int) (hq : q = 1 ∨ q = -1) (k : Nat) :
    gaussCount (-(n : Int)) q (n * n + 1) k ⟨0, 0⟩ = if n = 1 then aSeq k else bSeq k := by
  have hle := two_n_le n hn
  have hiff := two_n_lt_iff n hn
  rw [gaussCount_eq (-(n : Int)) q (2 * (n : Int)) (n * n + 1) hq (by omega)
    (by simp [Int.natCast_add, Int.natCast_mul, Int.neg_mul_neg]), ofGauss_zero,
    quadratic_zero_count (2 * (n : Int)) (n * n + 1) (by omega) (by omega) k]
  by_cases h : n = 1
  · subst h; simp
  · simp only [h, hiff.mpr h, ↓reduceIte]

/-- Theorem 1.1, maximality, for the bases -n + i and -n - i (n ≥ 1): no Gaussian integer has
    more words of length k than 0. -/
theorem gaussian_max_multiplicity (n : Nat) (hn : 1 ≤ n) (q : Int) (hq : q = 1 ∨ q = -1)
    (k : Nat) (z : GaussInt) :
    gaussCount (-(n : Int)) q (n * n + 1) k z ≤ gaussCount (-(n : Int)) q (n * n + 1) k ⟨0, 0⟩ := by
  have hle := two_n_le n hn
  have hN : (((n * n + 1 : Nat)) : Int) = -(n : Int) * -(n : Int) + 1 := by
    simp [Int.natCast_add, Int.natCast_mul, Int.neg_mul_neg]
  rw [gaussCount_eq (-(n : Int)) q (2 * (n : Int)) (n * n + 1) hq (by omega) hN,
    gaussCount_eq (-(n : Int)) q (2 * (n : Int)) (n * n + 1) hq (by omega) hN, ofGauss_zero]
  exact quadratic_max_multiplicity (2 * (n : Int)) (n * n + 1) (by omega) (by omega) k _

/-- Proposition 5.2, last part: the four bases ±n ± i (n ≥ 1, digits 0, ..., n² + 1) have the
    same largest number of words of length k with the same value, a_k if n = 1 and b_k if
    n ≥ 2, and it is reached. -/
theorem gaussian_four_bases (n : Nat) (hn : 1 ≤ n) (p q : Int)
    (hp : p = (n : Int) ∨ p = -(n : Int)) (hq : q = 1 ∨ q = -1) (k : Nat) :
    (∀ z, gaussCount p q (n * n + 1) k z ≤ (if n = 1 then aSeq k else bSeq k)) ∧
    (∃ z, gaussCount p q (n * n + 1) k z = (if n = 1 then aSeq k else bSeq k)) := by
  have hle := two_n_le n hn
  have hiff := two_n_lt_iff n hn
  have hc : (if 2 * (n : Int) < ((n * n + 1 : Nat) : Int) then bSeq k else aSeq k) =
      (if n = 1 then aSeq k else bSeq k) := by
    by_cases h : n = 1
    · subst h; simp
    · simp only [h, hiff.mpr h, ↓reduceIte]
  have ht2 : (2 : Int) ≤ 2 * (n : Int) := by omega
  have htN : 2 * (n : Int) ≤ ((n * n + 1 : Nat) : Int) := by omega
  rcases hp with rfl | rfl
  · -- p = n: the base is -β with β = -n ∓ i, so t = -2n
    have hN : (((n * n + 1 : Nat)) : Int) = (n : Int) * (n : Int) + 1 := by
      simp [Int.natCast_add, Int.natCast_mul]
    obtain ⟨hb, w, hw⟩ := neg_quadratic_max (2 * (n : Int)) (n * n + 1) ht2 htN k
    rw [hc] at hb hw
    refine ⟨fun z => ?_, ⟨toGauss (n : Int) q w, ?_⟩⟩
    · rw [gaussCount_eq (n : Int) q (-(2 * (n : Int))) (n * n + 1) hq rfl hN]
      exact hb _
    · rw [gaussCount_eq (n : Int) q (-(2 * (n : Int))) (n * n + 1) hq rfl hN,
        ← (toGauss_eq_iff (n : Int) q hq w _).mp rfl]
      exact hw
  · -- p = -n: t = 2n, Theorem 5.1 directly
    refine ⟨fun z => ?_, ⟨⟨0, 0⟩, ?_⟩⟩
    · rw [← gaussian_zero_count n hn q hq k]
      exact gaussian_max_multiplicity n hn q hq k z
    · exact gaussian_zero_count n hn q hq k

/-! ## 11. Growth bounds (Corollary 4.1), in a form that needs no real numbers

The paper states B^(k-4) ≤ a_k ≤ B^k and ψ^(k-2) ≤ b_k ≤ ψ^k, where B and ψ are the positive
real roots of x⁵ = x⁴ + x² + 1 and x³ = x² + 1. The core library has no real numbers, so the
bounds are proved for every positive rational x = p/q in place of B (resp. ψ):

  * if x⁵ ≥ x⁴ + x² + 1 (that is, x ≥ B), then a_k ≤ x^k;
  * if 1 ≤ x and x⁵ ≤ x⁴ + x² + 1 (that is, 1 ≤ x ≤ B), then x^(k-4) ≤ a_k;

and the same for b with x³ and x² + 1 and the exponent k - 2. All inequalities are multiplied
by the denominators, so they are statements about natural numbers. Letting x tend to B (resp.
ψ) through rationals from above and from below gives the bounds of the paper; this last step,
and the fact that x ≥ B is equivalent to x⁵ ≥ x⁴ + x² + 1 for x > 0, are not formalized.
The polynomial identities in this section are checked by the core tactic `grind`. -/

private theorem q_le_p_of_five (p q : Nat) (hq : 0 < q)
    (H : q * p ^ 4 + q ^ 3 * p ^ 2 + q ^ 5 ≤ p ^ 5) : q ≤ p := by
  apply Classical.byContradiction
  intro hlt
  have h1 : p + 1 ≤ q := by omega
  have h2 := Nat.mul_le_mul_right (p ^ 4) h1
  have h3 : 0 < q ^ 5 := Nat.pow_pos hq
  grind

private theorem two_q3_le (p q : Nat) (hq : 0 < q) (hqp : q ≤ p)
    (H : q * p ^ 4 + q ^ 3 * p ^ 2 + q ^ 5 ≤ p ^ 5) : 2 * q ^ 3 ≤ p ^ 3 := by
  apply Classical.byContradiction
  intro hlt
  have h1 : p ^ 3 + 1 ≤ 2 * q ^ 3 := by omega
  have h2 := Nat.mul_le_mul_right (p ^ 2) h1
  have h3 : 0 < q ^ 5 := Nat.pow_pos hq
  have h4 : q ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hqp 2
  have h5 := Nat.mul_le_mul_left (q * p ^ 2) h4
  grind

private theorem three_q4_le (p q : Nat) (hq : 0 < q) (hqp : q ≤ p) (h23 : 2 * q ^ 3 ≤ p ^ 3)
    (H : q * p ^ 4 + q ^ 3 * p ^ 2 + q ^ 5 ≤ p ^ 5) : 3 * q ^ 4 ≤ p ^ 4 := by
  apply Classical.byContradiction
  intro hlt
  have h1 : p ^ 4 + 1 ≤ 3 * q ^ 4 := by omega
  have h2 := Nat.mul_le_mul_right p h1
  have h3 : 0 < q ^ 5 := Nat.pow_pos hq
  have h4 := Nat.mul_le_mul_left (q * p) h23
  have h5 := Nat.mul_le_mul_left (q ^ 3 * p) hqp
  grind

/-- Upper bound of Corollary 4.1 for a: if x = p/q satisfies x⁵ ≥ x⁴ + x² + 1, then
    a_k ≤ x^k, that is, a_k q^k ≤ p^k. -/
theorem aSeq_upper (p q : Nat) (hq : 0 < q) (H : q * p ^ 4 + q ^ 3 * p ^ 2 + q ^ 5 ≤ p ^ 5)
    (k : Nat) : aSeq k * q ^ k ≤ p ^ k := by
  have hqp := q_le_p_of_five p q hq H
  have h23 := two_q3_le p q hq hqp H
  have h34 := three_q4_le p q hq hqp h23 H
  refine strong_ind (P := fun k => aSeq k * q ^ k ≤ p ^ k) (fun k ih => ?_) k
  match k with
  | 0 => simp [aSeq]
  | 1 => simpa [aSeq] using hqp
  | 2 => simpa [aSeq] using Nat.pow_le_pow_left hqp 2
  | 3 => simpa [aSeq] using h23
  | 4 => simpa [aSeq] using h34
  | j + 5 =>
    have A4 := ih (j + 4) (by omega)
    have A2 := ih (j + 2) (by omega)
    have A0 := ih j (by omega)
    show (aSeq (j + 4) + aSeq (j + 2) + aSeq j) * q ^ (j + 5) ≤ p ^ (j + 5)
    simp only [Nat.pow_add] at A4 A2 ⊢
    generalize q ^ j = Q at A4 A2 A0 ⊢
    generalize p ^ j = P at A4 A2 A0 ⊢
    have h4 := Nat.mul_le_mul_right q A4
    have h2 := Nat.mul_le_mul_right (q ^ 3) A2
    have h0 := Nat.mul_le_mul_right (q ^ 5) A0
    have hH := Nat.mul_le_mul_left P H
    grind

/-- Lower bound of Corollary 4.1 for a: if x = p/q satisfies 1 ≤ x and x⁵ ≤ x⁴ + x² + 1, then
    x^(k-4) ≤ a_k, that is, x^k ≤ a_k x⁴, that is, p^k q⁴ ≤ a_k q^k p⁴. -/
theorem aSeq_lower (p q : Nat) (hqp : q ≤ p) (H : p ^ 5 ≤ q * p ^ 4 + q ^ 3 * p ^ 2 + q ^ 5)
    (k : Nat) : p ^ k * q ^ 4 ≤ aSeq k * q ^ k * p ^ 4 := by
  refine strong_ind (P := fun k => p ^ k * q ^ 4 ≤ aSeq k * q ^ k * p ^ 4) (fun k ih => ?_) k
  match k with
  | 0 => simpa [aSeq] using Nat.pow_le_pow_left hqp 4
  | 1 =>
    have h := Nat.mul_le_mul_left (p * q) (Nat.pow_le_pow_left hqp 3)
    simp only [aSeq, Nat.pow_one, Nat.one_mul]
    grind
  | 2 =>
    have h := Nat.mul_le_mul_left (p ^ 2 * q ^ 2) (Nat.pow_le_pow_left hqp 2)
    simp only [aSeq, Nat.one_mul]
    grind
  | 3 =>
    have h := Nat.mul_le_mul_left (p ^ 3 * q ^ 3) hqp
    simp only [aSeq]
    grind
  | 4 =>
    simp only [aSeq]
    have h : 0 ≤ p ^ 4 * q ^ 4 := Nat.zero_le _
    grind
  | j + 5 =>
    have A4 := ih (j + 4) (by omega)
    have A2 := ih (j + 2) (by omega)
    have A0 := ih j (by omega)
    show p ^ (j + 5) * q ^ 4 ≤ (aSeq (j + 4) + aSeq (j + 2) + aSeq j) * q ^ (j + 5) * p ^ 4
    simp only [Nat.pow_add] at A4 A2 ⊢
    generalize q ^ j = Q at A4 A2 A0 ⊢
    generalize p ^ j = P at A4 A2 A0 ⊢
    have h4 := Nat.mul_le_mul_right q A4
    have h2 := Nat.mul_le_mul_right (q ^ 3) A2
    have h0 := Nat.mul_le_mul_right (q ^ 5) A0
    have hH := Nat.mul_le_mul_left (P * q ^ 4) H
    grind

private theorem q_le_p_of_three (p q : Nat) (hq : 0 < q) (H : q * p ^ 2 + q ^ 3 ≤ p ^ 3) :
    q ≤ p := by
  apply Classical.byContradiction
  intro hlt
  have h1 : p + 1 ≤ q := by omega
  have h2 := Nat.mul_le_mul_right (p ^ 2) h1
  have h3 : 0 < q ^ 3 := Nat.pow_pos hq
  grind

/-- Upper bound of Corollary 4.1 for b: if x = p/q satisfies x³ ≥ x² + 1, then b_k ≤ x^k,
    that is, b_k q^k ≤ p^k. -/
theorem bSeq_upper (p q : Nat) (hq : 0 < q) (H : q * p ^ 2 + q ^ 3 ≤ p ^ 3) (k : Nat) :
    bSeq k * q ^ k ≤ p ^ k := by
  have hqp := q_le_p_of_three p q hq H
  refine strong_ind (P := fun k => bSeq k * q ^ k ≤ p ^ k) (fun k ih => ?_) k
  match k with
  | 0 => simp [bSeq]
  | 1 => simpa [bSeq] using hqp
  | 2 => simpa [bSeq] using Nat.pow_le_pow_left hqp 2
  | j + 3 =>
    have A2 := ih (j + 2) (by omega)
    have A0 := ih j (by omega)
    show (bSeq (j + 2) + bSeq j) * q ^ (j + 3) ≤ p ^ (j + 3)
    simp only [Nat.pow_add] at A2 ⊢
    generalize q ^ j = Q at A2 A0 ⊢
    generalize p ^ j = P at A2 A0 ⊢
    have h2 := Nat.mul_le_mul_right q A2
    have h0 := Nat.mul_le_mul_right (q ^ 3) A0
    have hH := Nat.mul_le_mul_left P H
    grind

/-- Lower bound of Corollary 4.1 for b: if x = p/q satisfies 1 ≤ x and x³ ≤ x² + 1, then
    x^(k-2) ≤ b_k, that is, x^k ≤ b_k x², that is, p^k q² ≤ b_k q^k p². -/
theorem bSeq_lower (p q : Nat) (hqp : q ≤ p) (H : p ^ 3 ≤ q * p ^ 2 + q ^ 3) (k : Nat) :
    p ^ k * q ^ 2 ≤ bSeq k * q ^ k * p ^ 2 := by
  refine strong_ind (P := fun k => p ^ k * q ^ 2 ≤ bSeq k * q ^ k * p ^ 2) (fun k ih => ?_) k
  match k with
  | 0 => simpa [bSeq] using Nat.pow_le_pow_left hqp 2
  | 1 =>
    have h := Nat.mul_le_mul_left (p * q) hqp
    simp only [bSeq, Nat.pow_one, Nat.one_mul]
    grind
  | 2 =>
    simp only [bSeq, Nat.one_mul]
    grind
  | j + 3 =>
    have A2 := ih (j + 2) (by omega)
    have A0 := ih j (by omega)
    show p ^ (j + 3) * q ^ 2 ≤ (bSeq (j + 2) + bSeq j) * q ^ (j + 3) * p ^ 2
    simp only [Nat.pow_add] at A2 ⊢
    generalize q ^ j = Q at A2 A0 ⊢
    generalize p ^ j = P at A2 A0 ⊢
    have h2 := Nat.mul_le_mul_right q A2
    have h0 := Nat.mul_le_mul_right (q ^ 3) A0
    have hH := Nat.mul_le_mul_left (P * q ^ 2) H
    grind

end QuadraticBases

-- Axiom audit: no sorry, no native_decide, only the standard Lean axioms
#print axioms QuadraticBases.quadratic_zero_count
#print axioms QuadraticBases.quadratic_max_multiplicity
#print axioms QuadraticBases.quadratic_main
#print axioms QuadraticBases.counterexample_t1
#print axioms QuadraticBases.zero_words_are_block_words
#print axioms QuadraticBases.zero_words_of_length
#print axioms QuadraticBases.block_splitting_unique
#print axioms QuadraticBases.neg_base_count
#print axioms QuadraticBases.neg_base_bound_iff
#print axioms QuadraticBases.neg_base_attained_iff
#print axioms QuadraticBases.neg_quadratic_max
#print axioms QuadraticBases.gaussian_zero_count
#print axioms QuadraticBases.gaussian_max_multiplicity
#print axioms QuadraticBases.gaussian_four_bases
#print axioms QuadraticBases.aSeq_upper
#print axioms QuadraticBases.aSeq_lower
#print axioms QuadraticBases.bSeq_upper
#print axioms QuadraticBases.bSeq_lower
