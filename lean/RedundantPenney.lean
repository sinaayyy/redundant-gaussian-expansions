/-
  RedundantPenney.lean
  ====================
  Lean 4 proof (core library only, no Mathlib, no sorry, no native_decide) of the maximal
  multiplicity theorem for the Gaussian-integer bases β_n = -n + i with the digits
  {0, 1, ..., N}, N = n^2 + 1 (one redundant digit). Here g k z is the number of digit words
  of length k whose value in base β_n is z, defined directly by filtering all (N + 1)^k words.

  Main results:
    n = 1 (Penney's base β = -1 + i, digits {0, 1, 2}):
      - `penney_zero_eq_comp`:     g k 0 = a k  (compositions of k into parts {1, 3, 5}).
      - `penney_max_multiplicity`: g k z ≤ g k 0 for every z.
    n ≥ 2:
      - `general_zero_eq_comp`:     gGen n k 0 = bSeq k  (compositions of k into parts {1, 3}).
      - `general_max_multiplicity`: gGen n k z ≤ gGen n k 0 for every z.

  How (Section 3 of the paper, for both cases):
    1. One-digit step: writing z = β_n y + s, the value g_{k+1}(z) is g_k at one or two points
       (`gGen_transition_ndvd`, `gGen_transition_dvd`, valid for every n).
    2. For n = 1 we show g = gGen 1, then prove six bounds S, P, Q, A, B, F on sums of g_m over
       small patterns of points, simultaneously by induction on m (`sixOne_all`).
       For n ≥ 2 the same scheme uses the six bounds S, P, Q, I, A, B (`sixBounds_all`).
    3. The bound S together with the value at 0 gives the maximality.
  `#print axioms` at the end lists only the standard axioms.
-/

namespace RedundantPenney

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

/-! ## 1. Gaussian integers Z[i] -/

structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GaussInt

def zero : GaussInt := ⟨0, 0⟩
def one : GaussInt := ⟨1, 0⟩
def beta : GaussInt := ⟨-1, 1⟩

def add (a b : GaussInt) : GaussInt := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : GaussInt) : GaussInt := ⟨a.re - b.re, a.im - b.im⟩
def mul (a b : GaussInt) : GaussInt :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

/-- β_n = -n + i, γ_n = n + i (so β_n γ_n = -N), N = n^2 + 1. -/
def betaN (n : Nat) : GaussInt := ⟨-(n : Int), 1⟩
def gammaN (n : Nat) : GaussInt := ⟨(n : Int), 1⟩
def normN (n : Nat) : Nat := n * n + 1

theorem ext_iff {a b : GaussInt} : a = b ↔ a.re = b.re ∧ a.im = b.im := by
  cases a; cases b; simp

end GaussInt

open GaussInt

/-! ## 2. Definitions for n = 1 (Penney's base β = -1 + i, digits {0, 1, 2}) -/

/-- Horner evaluation of a digit word (d_0, ..., d_{k-1}) in base β = -1 + i. -/
def evalDigits : List Nat → GaussInt
  | [] => zero
  | d :: ds => add ⟨(d : Int), 0⟩ (mul beta (evalDigits ds))

/-- All length-k words over {0, 1, 2}. -/
def words : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 =>
    let prev := words k
    (prev.map (0 :: ·)) ++ (prev.map (1 :: ·)) ++ (prev.map (2 :: ·))

/-- g k z = number of length-k words in {0, 1, 2}^k evaluating to z in base β = -1 + i. -/
def g (k : Nat) (z : GaussInt) : Nat :=
  ((words k).filter (fun w => evalDigits w == z)).length

/-- Number of compositions of k into parts {1, 3, 5} (OEIS A060961). -/
def a : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | k + 5 => a (k + 4) + a (k + 2) + a k

/-! ## 3. General base β_n = -n + i, digits {0, ..., N}: definitions and the one-digit step -/

/-- Horner evaluation of a digit word in base β_n = -n + i. -/
def evalDigitsGen (n : Nat) : List Nat → GaussInt
  | [] => zero
  | d :: ds => add ⟨(d : Int), 0⟩ (mul (betaN n) (evalDigitsGen n ds))

/-- All length-k words over {0, 1, ..., N}. -/
def wordsGen (N : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => (List.range (N + 1)).flatMap (fun d => (wordsGen N k).map (d :: ·))

/-- gGen n k z = number of length-k words in {0, ..., n^2+1}^k evaluating to z in base -n + i. -/
def gGen (n k : Nat) (z : GaussInt) : Nat :=
  ((wordsGen (normN n) k).filter (fun w => evalDigitsGen n w == z)).length

/-! ### Exact Division by β_n = -n + i in Z[i] -/

/-- Exact division decomposition in Z[i] modulo β_n = -n + i:
    every z = (r, t) writes uniquely as z = β_n * quotBetaN n z + remBetaN n z
    with 0 ≤ remBetaN n z < N = n^2 + 1. -/
def remBetaN (n : Nat) (z : GaussInt) : Int :=
  (z.re + (n : Int) * z.im) % (normN n : Int)

def quotBetaN (n : Nat) (z : GaussInt) : GaussInt :=
  let q := (z.re + (n : Int) * z.im) / (normN n : Int)
  ⟨z.im - (n : Int) * q, -q⟩

theorem normN_pos (n : Nat) : (normN n : Int) > 0 := by
  unfold normN
  have : n * n ≥ 0 := Nat.zero_le _
  omega

theorem betaN_mul_gammaN (n : Nat) :
    mul (betaN n) (gammaN n) = ⟨-(normN n : Int), 0⟩ := by
  unfold mul betaN gammaN normN
  simp only [ext_iff, Int.natCast_add, Int.natCast_mul, Int.neg_mul, Int.mul_one, Int.one_mul]
  omega

theorem gammaN_eq_betaN_add_2n (n : Nat) :
    gammaN n = add (betaN n) ⟨2 * (n : Int), 0⟩ := by
  unfold gammaN betaN add
  simp only [ext_iff]
  omega

theorem z_eq_betaN_mul_quot_add_rem (n : Nat) (z : GaussInt) :
    z = add (mul (betaN n) (quotBetaN n z)) ⟨remBetaN n z, 0⟩ := by
  cases z with | mk r t =>
  unfold mul add betaN quotBetaN remBetaN normN
  simp only [ext_iff]
  have hdiv := Int.mul_ediv_add_emod (r + (n : Int) * t) ((n * n + 1 : Nat) : Int)
  generalize hq : (r + (n : Int) * t) / ((n * n + 1 : Nat) : Int) = q at hdiv ⊢
  generalize hrem : (r + (n : Int) * t) % ((n * n + 1 : Nat) : Int) = rem at hdiv ⊢
  have hN : ((n * n + 1 : Nat) : Int) = (n : Int) * (n : Int) + 1 := by simp
  rw [hN] at hdiv
  have h1 : -(n : Int) * (t - (n : Int) * q) = -((n : Int) * t) + ((n : Int) * (n : Int)) * q := by
    rw [Int.mul_sub, Int.neg_mul, Int.neg_mul, Int.mul_assoc]; omega
  have h2 : ((n : Int) * (n : Int) + 1) * q = ((n : Int) * (n : Int)) * q + q := by
    rw [Int.add_mul, Int.one_mul]
  have h3 : -(n : Int) * (-q) = (n : Int) * q := by rw [Int.neg_mul_neg]
  constructor <;> omega

theorem remBetaN_bounds (n : Nat) (z : GaussInt) :
    0 ≤ remBetaN n z ∧ remBetaN n z < (normN n : Int) := by
  unfold remBetaN
  have hpos := normN_pos n
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hpos⟩

/-- Characterization of d + β_n * w = β_n * u + s (for integers d, s). -/
theorem add_mul_betaN_eq_iff (n : Nat) (u w : GaussInt) (d s : Int) :
    add ⟨d, 0⟩ (mul (betaN n) w) = add (mul (betaN n) u) ⟨s, 0⟩ ↔
      (s - d) % (normN n : Int) = 0 ∧
      w = add u ⟨-((n : Int) * ((s - d) / (normN n : Int))), -((s - d) / (normN n : Int))⟩ := by
  have hNpos : (normN n : Int) > 0 := normN_pos n
  have hN : (normN n : Int) = (n : Int) * (n : Int) + 1 := by unfold normN; simp
  constructor
  · intro h
    cases u with | mk u1 u2 =>
    cases w with | mk w1 w2 =>
    unfold add mul betaN at h
    simp only [ext_iff] at h
    have hneg_w1 : -(n : Int) * w1 = -((n : Int) * w1) := Int.neg_mul _ _
    have hneg_u1 : -(n : Int) * u1 = -((n : Int) * u1) := Int.neg_mul _ _
    have hneg_w2 : -(n : Int) * w2 = -((n : Int) * w2) := Int.neg_mul _ _
    have hneg_u2 : -(n : Int) * u2 = -((n : Int) * u2) := Int.neg_mul _ _
    have him : w1 - u1 = (n : Int) * (w2 - u2) := by
      rw [Int.mul_sub]; omega
    have hnw : (n : Int) * (w1 - u1) = ((n : Int) * (n : Int)) * (w2 - u2) := by
      rw [him, Int.mul_assoc]
    have hre : s - d = (normN n : Int) * (-(w2 - u2)) := by
      rw [hN, Int.add_mul, Int.one_mul, Int.mul_neg, ← hnw, Int.mul_sub]
      omega
    have hmod : (s - d) % (normN n : Int) = 0 := by
      rw [hre, Int.mul_emod_right]
    have hq : (s - d) / (normN n : Int) = -(w2 - u2) := by
      rw [hre, Int.mul_ediv_cancel_left _ (by omega)]
    refine ⟨hmod, ?_⟩
    simp only [add, ext_iff]
    rw [hq, Int.mul_neg, Int.neg_neg]
    omega
  · rintro ⟨hmod, rfl⟩
    have hdiv := Int.mul_ediv_add_emod (s - d) (normN n : Int)
    rw [hmod, Int.add_zero] at hdiv
    generalize hq : (s - d) / (normN n : Int) = q at hdiv ⊢
    cases u with | mk u1 u2 =>
    unfold add mul betaN at ⊢
    simp only [ext_iff]
    rw [hN] at hdiv
    have h1 : -(n : Int) * (u1 + -((n : Int) * q)) = -(n : Int) * u1 + ((n : Int) * (n : Int)) * q := by
      simp only [Int.mul_add, Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.mul_assoc]
    have h2 : ((n : Int) * (n : Int) + 1) * q = ((n : Int) * (n : Int)) * q + q := by
      rw [Int.add_mul, Int.one_mul]
    have h3 : -(n : Int) * (u2 + -q) = -(n : Int) * u2 + (n : Int) * q := by
      simp only [Int.mul_add, Int.mul_neg, Int.neg_mul, Int.neg_neg]
    constructor <;> omega

/-- Helper: u + (-n * q, -q) = sub u (q * γ_n). -/
def subMulGamma (n : Nat) (u : GaussInt) (q : Int) : GaussInt :=
  ⟨u.re - (n : Int) * q, u.im - q⟩

theorem subMulGamma_eq (n : Nat) (u : GaussInt) (q : Int) :
    add u ⟨-((n : Int) * q), -q⟩ = subMulGamma n u q := by
  cases u; simp only [add, subMulGamma, ext_iff]; omega

/-! ### Lemma: Transition Rule for General Base β_n = -n + i -/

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

private theorem filter_map_cons_gen (n k d : Nat) (u : GaussInt) (s : Int) :
    (((wordsGen (normN n) k).map (d :: ·)).filter
      (fun w => evalDigitsGen n w == add (mul (betaN n) u) ⟨s, 0⟩)).length =
      if (s - (d : Int)) % (normN n : Int) = 0 then
        gGen n k (subMulGamma n u ((s - (d : Int)) / (normN n : Int)))
      else 0 := by
  rw [List.filter_map]
  simp only [List.length_map, Function.comp_def, evalDigitsGen]
  by_cases hmod : (s - (d : Int)) % (normN n : Int) = 0
  · simp only [hmod, ↓reduceIte, gGen]
    congr 1
    apply List.filter_congr
    intro w _
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, add_mul_betaN_eq_iff, hmod, true_and, subMulGamma_eq]
  · simp only [hmod, ↓reduceIte]
    have hfilt : (wordsGen (normN n) k).filter
        (fun w => add ⟨(d : Int), 0⟩ (mul (betaN n) (evalDigitsGen n w)) == add (mul (betaN n) u) ⟨s, 0⟩) = [] := by
      rw [List.filter_eq_nil_iff]
      intro w _
      simp only [beq_iff_eq]
      intro hEq
      rw [add_mul_betaN_eq_iff] at hEq
      exact hmod hEq.1
    rw [hfilt]; rfl

theorem gGen_zero (n : Nat) (z : GaussInt) : gGen n 0 z = if z = zero then 1 else 0 := by
  unfold gGen wordsGen
  simp only [List.filter, evalDigitsGen]
  by_cases h : z = zero
  · subst h; decide
  · have h' : (zero == z) = false := by
      cases hEq : (zero == z)
      · rfl
      · exact absurd (eq_of_beq hEq).symm h
    rw [h']; simp [h]

private theorem list_sum_zero {α : Type} (l : List α) (f : α → Nat) (h : ∀ x ∈ l, f x = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

/-- One-digit step (Lemma `lem:step` of the paper), for every n, k, u ∈ Z[i], s ∈ Z:
    - if N ∤ s: gGen n (k+1) (β_n u + s) = gGen n k (u - (s / N) γ_n)
    - if N ∣ s: gGen n (k+1) (β_n u + s) = gGen n k (u - (s / N) γ_n) + gGen n k (u - (s / N - 1) γ_n). -/
theorem gGen_transition_ndvd (n k : Nat) (u : GaussInt) (s : Int)
    (hndvd : s % (normN n : Int) ≠ 0) :
    gGen n (k + 1) (add (mul (betaN n) u) ⟨s, 0⟩) =
      gGen n k (subMulGamma n u (s / (normN n : Int))) := by
  change ((wordsGen (normN n) (k + 1)).filter _).length = _
  simp only [wordsGen]
  rw [filter_flatMap_len]
  have hNpos : (normN n : Int) > 0 := normN_pos n
  let r : Nat := (s % (normN n : Int)).toNat
  have hr_eq : (r : Int) = s % (normN n : Int) := by
    have hnn := Int.emod_nonneg s (by omega : (normN n : Int) ≠ 0)
    exact Int.toNat_of_nonneg hnn
  have hr_lt : r < normN n + 1 := by
    have hlt := Int.emod_lt_of_pos s hNpos
    omega
  have hr_pos : 0 < (r : Int) := by omega
  have h_eq : (List.range (normN n + 1)).map
      (fun d => (((wordsGen (normN n) k).map (d :: ·)).filter
        (fun w => evalDigitsGen n w == add (mul (betaN n) u) ⟨s, 0⟩)).length) =
      (List.range (normN n + 1)).map
      (fun d => if d = r then gGen n k (subMulGamma n u (s / (normN n : Int))) else 0) := by
    apply List.map_congr_left
    intro d hd
    rw [List.mem_range] at hd
    rw [filter_map_cons_gen]
    by_cases hdr : d = r
    · subst hdr
      have hmod0 : (s - (r : Int)) % (normN n : Int) = 0 := by
        rw [hr_eq]
        have h1 := Int.mul_ediv_add_emod s (normN n : Int)
        have h2 : s - s % (normN n : Int) = (normN n : Int) * (s / (normN n : Int)) := by omega
        rw [h2, Int.mul_emod_right]
      have hdiv_eq : (s - (r : Int)) / (normN n : Int) = s / (normN n : Int) := by
        rw [hr_eq]
        have h1 := Int.mul_ediv_add_emod s (normN n : Int)
        have h2 : s - s % (normN n : Int) = (normN n : Int) * (s / (normN n : Int)) := by omega
        rw [h2, Int.mul_ediv_cancel_left _ (by omega)]
      simp only [hmod0, ↓reduceIte, hdiv_eq]
    · have hmod_ne : (s - (d : Int)) % (normN n : Int) ≠ 0 := by
        intro h0
        have h1 := Int.mul_ediv_add_emod s (normN n : Int)
        have h2 := Int.mul_ediv_add_emod (s - (d : Int)) (normN n : Int)
        rw [h0, Int.add_zero] at h2
        -- (s % N) - d = N * (q2 - q1), with 0 < s % N < N and 0 ≤ d ≤ N => d = s % N
        have hdiff : (r : Int) - (d : Int) = (normN n : Int) * ((s - (d : Int)) / (normN n : Int) - s / (normN n : Int)) := by
          rw [Int.mul_sub]; omega
        generalize hkq : (s - (d : Int)) / (normN n : Int) - s / (normN n : Int) = kq at hdiff
        have hlt : (r : Int) < (normN n : Int) := by rw [hr_eq]; exact Int.emod_lt_of_pos s hNpos
        have hd_le : (d : Int) ≤ (normN n : Int) := by omega
        by_cases hk0 : kq = 0
        · rw [hk0] at hdiff; omega
        · by_cases hkpos : kq ≥ 1
          · have : (normN n : Int) * kq ≥ (normN n : Int) * 1 := Int.mul_le_mul_of_nonneg_left hkpos (by omega)
            omega
          · have hkneg : kq ≤ -1 := by omega
            have : (normN n : Int) * kq ≤ (normN n : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hkneg (by omega)
            omega
      simp only [hmod_ne, hdr, ↓reduceIte]
  rw [h_eq]
  exact sum_map_ite_eq (List.range (normN n + 1))
    (fun _ => gGen n k (subMulGamma n u (s / (normN n : Int)))) r List.nodup_range (List.mem_range.mpr hr_lt)

theorem gGen_transition_dvd (n k : Nat) (u : GaussInt) (s : Int)
    (hdvd : s % (normN n : Int) = 0) :
    gGen n (k + 1) (add (mul (betaN n) u) ⟨s, 0⟩) =
      gGen n k (subMulGamma n u (s / (normN n : Int))) +
      gGen n k (subMulGamma n u (s / (normN n : Int) - 1)) := by
  change ((wordsGen (normN n) (k + 1)).filter _).length = _
  simp only [wordsGen]
  rw [filter_flatMap_len]
  have hNpos : (normN n : Int) > 0 := normN_pos n
  -- Split List.range (N + 1) = 0 :: (mid ++ [N])
  -- Even simpler: List.range (N + 1) = [0] ++ (List.range (N - 1)).map (· + 1) ++ [N]
  have hrange : List.range (normN n + 1) = 0 :: ((List.range (normN n - 1)).map (· + 1) ++ [normN n]) := by
    have h1 : normN n ≥ 1 := by unfold normN; omega
    have h2 : normN n + 1 = (normN n - 1) + 1 + 1 := by omega
    rw [h2, List.range_succ, List.range_succ_eq_map]
    simp only [List.cons_append, show normN n - 1 + 1 = normN n by omega]
  rw [hrange]
  simp only [List.map_cons, List.map_append, List.map_nil, List.sum_cons, List.sum_append, List.sum_nil, Nat.add_zero]
  rw [filter_map_cons_gen, filter_map_cons_gen]
  have h0 : (s - ((0 : Nat) : Int)) % (normN n : Int) = 0 := by simpa using hdvd
  have hN : (s - ((normN n : Nat) : Int)) % (normN n : Int) = 0 := by
    have : s - (normN n : Int) = s + (normN n : Int) * (-1) := by omega
    rw [this, Int.add_mul_emod_self_left]; exact hdvd
  have hdiv0 : (s - ((0 : Nat) : Int)) / (normN n : Int) = s / (normN n : Int) := by simp
  have hdivN : (s - ((normN n : Nat) : Int)) / (normN n : Int) = s / (normN n : Int) - 1 := by
    have h1 := Int.mul_ediv_add_emod s (normN n : Int)
    rw [hdvd, Int.add_zero] at h1
    have h2 : s - (normN n : Int) = (normN n : Int) * (s / (normN n : Int) - 1) := by
      rw [Int.mul_sub, Int.mul_one]; omega
    rw [h2, Int.mul_ediv_cancel_left _ (by omega)]
  have hmid : (((List.range (normN n - 1)).map (· + 1)).map
      (fun d => (((wordsGen (normN n) k).map (d :: ·)).filter
        (fun w => evalDigitsGen n w == add (mul (betaN n) u) ⟨s, 0⟩)).length)).sum = 0 := by
    apply list_sum_zero
    intro d hd
    rw [List.mem_map] at hd
    obtain ⟨j, hj, rfl⟩ := hd
    rw [List.mem_range] at hj
    rw [filter_map_cons_gen]
    have hne : (s - ((j + 1 : Nat) : Int)) % (normN n : Int) ≠ 0 := by
      intro h0'
      have h1 := Int.mul_ediv_add_emod s (normN n : Int)
      have h2 := Int.mul_ediv_add_emod (s - ((j + 1 : Nat) : Int)) (normN n : Int)
      rw [hdvd, Int.add_zero] at h1
      rw [h0', Int.add_zero] at h2
      have hdiff : ((j + 1 : Nat) : Int) = (normN n : Int) * (s / (normN n : Int) - (s - ((j + 1 : Nat) : Int)) / (normN n : Int)) := by
        rw [Int.mul_sub]; omega
      generalize hkq : s / (normN n : Int) - (s - ((j + 1 : Nat) : Int)) / (normN n : Int) = kq at hdiff
      have hj1 : 0 < ((j + 1 : Nat) : Int) := by omega
      have hj2 : ((j + 1 : Nat) : Int) < (normN n : Int) := by omega
      by_cases hk0 : kq ≤ 0
      · have : (normN n : Int) * kq ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hk0
        omega
      · have hk1 : kq ≥ 1 := by omega
        have : (normN n : Int) * kq ≥ (normN n : Int) * 1 := Int.mul_le_mul_of_nonneg_left hk1 (by omega)
        omega
    simp only [hne, ↓reduceIte]
  rw [hmid, Nat.zero_add]
  simp only [h0, hN, hdiv0, hdivN, ↓reduceIte]

/-! ### One-digit step at the residues used below (valid for every n) -/

/-- Helper relating subMulGamma n u q to add/sub with gammaN n. -/
private theorem subMulGamma_zero (n : Nat) (u : GaussInt) : subMulGamma n u 0 = u := by
  cases u; simp [subMulGamma]

private theorem subMulGamma_neg_one (n : Nat) (u : GaussInt) :
    subMulGamma n u (-1) = add u (gammaN n) := by
  cases u; simp only [subMulGamma, add, gammaN, ext_iff]; omega

private theorem subMulGamma_one (n : Nat) (u : GaussInt) :
    subMulGamma n u 1 = sub u (gammaN n) := by
  cases u; simp only [subMulGamma, sub, gammaN, Int.mul_one]

private theorem u_offsets (n : Nat) (y : GaussInt) :
    let u := sub (add y one) (gammaN n)
    add u (gammaN n) = add y one ∧
    sub (add u (gammaN n)) one = y := by
  cases y; simp only [add, sub, gammaN, one, ext_iff]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private theorem y_sub_gamma_offsets (n : Nat) (y : GaussInt) :
    add (sub y (gammaN n)) (gammaN n) = y ∧
    add (sub y (gammaN n)) one = sub (add y one) (gammaN n) := by
  cases y; simp only [add, sub, gammaN, one, ext_iff]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private theorem gGen_ltN (n m : Nat) (w : GaussInt) (s : Int) (hs1 : 0 < s) (hs2 : s < (normN n : Int)) :
    gGen n (m + 1) (add (mul (betaN n) w) ⟨s, 0⟩) = gGen n m w := by
  rw [gGen_transition_ndvd n m w s (by rw [Int.emod_eq_of_lt (by omega) hs2]; omega)]
  rw [Int.ediv_eq_zero_of_lt (by omega) hs2, subMulGamma_zero]

private theorem gGen_eqN (n m : Nat) (w : GaussInt) :
    gGen n (m + 1) (add (mul (betaN n) w) ⟨(normN n : Int), 0⟩) =
      gGen n m (sub w (gammaN n)) + gGen n m w := by
  have hNpos : (normN n : Int) > 0 := normN_pos n
  rw [gGen_transition_dvd n m w (normN n : Int) Int.emod_self]
  rw [Int.ediv_self (by omega), show (1 : Int) - 1 = 0 from rfl, subMulGamma_one, subMulGamma_zero]

private theorem gGen_gtN (n m : Nat) (w : GaussInt) (s : Int)
    (hs1 : (normN n : Int) < s) (hs2 : s < 2 * (normN n : Int)) :
    gGen n (m + 1) (add (mul (betaN n) w) ⟨s, 0⟩) = gGen n m (sub w (gammaN n)) := by
  have hNpos : (normN n : Int) > 0 := normN_pos n
  have hmod : s % (normN n : Int) = s - (normN n : Int) := by
    calc s % (normN n : Int)
        = ((s - (normN n : Int)) + (normN n : Int) * 1) % (normN n : Int) := by congr 1; omega
      _ = (s - (normN n : Int)) % (normN n : Int) := Int.add_mul_emod_self_left _ _ _
      _ = s - (normN n : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  have hdiv : s / (normN n : Int) = 1 := by
    have h1 := Int.mul_ediv_add_emod s (normN n : Int)
    rw [hmod] at h1
    have : (normN n : Int) * (s / (normN n : Int)) = (normN n : Int) * 1 := by omega
    exact Int.eq_of_mul_eq_mul_left (by omega) this
  rw [gGen_transition_ndvd n m w s (by rw [hmod]; omega), hdiv, subMulGamma_one]

/-- One-digit step at a multiple of β_n: the two children are w and w + γ_n. -/
private theorem gGen_s0 (n m : Nat) (w : GaussInt) :
    gGen n (m + 1) (add (mul (betaN n) w) ⟨0, 0⟩) = gGen n m w + gGen n m (add w (gammaN n)) := by
  rw [gGen_transition_dvd n m w 0 (by simp)]
  simp only [Int.zero_ediv, show (0 : Int) - 1 = -1 from rfl, subMulGamma_zero, subMulGamma_neg_one]

private theorem sub_one_add_one (y : GaussInt) : add (sub y one) one = y := by
  cases y; simp only [add, sub, one, ext_iff]; omega

private theorem add_gamma_sub_one (n : Nat) (y : GaussInt) :
    sub (add y (gammaN n)) one = add (sub y one) (gammaN n) := by
  cases y; simp only [add, sub, gammaN, one, ext_iff]; omega


/-! ===========================================================================
    PART I: Case n = 1 (Penney's base β = -1 + i, N = 2, γ = 1 + i)
    =========================================================================== -/

/-! ### g is the case n = 1 of gGen -/

theorem words_eq_wordsGen (k : Nat) : words k = wordsGen (normN 1) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show _ = (List.range 3).flatMap (fun d => (wordsGen (normN 1) k).map (d :: ·))
    rw [show List.range 3 = [0, 1, 2] from rfl]
    simp only [words, ih, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

theorem evalDigits_eq (w : List Nat) : evalDigits w = evalDigitsGen 1 w := by
  induction w with
  | nil => rfl
  | cons d ds ih =>
    show add _ (mul beta (evalDigits ds)) = add _ (mul (betaN 1) (evalDigitsGen 1 ds))
    rw [ih]; rfl

theorem g_eq_gGen_one (k : Nat) (z : GaussInt) : g k z = gGen 1 k z := by
  unfold g gGen
  rw [words_eq_wordsGen]
  congr 2
  funext w
  rw [evalDigits_eq]

/-! ### One-digit step for N = 2: z = β y + s with s ∈ {-1, 0, 1, 2, 3} -/

private theorem one_sm1 (m : Nat) (w : GaussInt) :
    gGen 1 (m + 1) (add (mul (betaN 1) w) ⟨-1, 0⟩) = gGen 1 m (add w (gammaN 1)) := by
  rw [gGen_transition_ndvd 1 m w (-1) (by decide)]
  rw [show (-1 : Int) / ((normN 1 : Nat) : Int) = -1 by decide, subMulGamma_neg_one]

private theorem one_s1 (m : Nat) (w : GaussInt) :
    gGen 1 (m + 1) (add (mul (betaN 1) w) ⟨1, 0⟩) = gGen 1 m w :=
  gGen_ltN 1 m w 1 (by decide) (by decide)

private theorem one_s2 (m : Nat) (w : GaussInt) :
    gGen 1 (m + 1) (add (mul (betaN 1) w) ⟨2, 0⟩) = gGen 1 m (sub w (gammaN 1)) + gGen 1 m w :=
  gGen_eqN 1 m w

private theorem one_s3 (m : Nat) (w : GaussInt) :
    gGen 1 (m + 1) (add (mul (betaN 1) w) ⟨3, 0⟩) = gGen 1 m (sub w (gammaN 1)) :=
  gGen_gtN 1 m w 3 (by decide) (by decide)

/-- Every x is β y or β y + 1. -/
private theorem decomp_one (x : GaussInt) :
    ∃ y, x = add (mul (betaN 1) y) ⟨0, 0⟩ ∨ x = add (mul (betaN 1) y) ⟨1, 0⟩ := by
  have hx := z_eq_betaN_mul_quot_add_rem 1 x
  have hb := remBetaN_bounds 1 x
  have hN : ((normN 1 : Nat) : Int) = 2 := rfl
  rw [hN] at hb
  generalize remBetaN 1 x = r at hx hb
  refine ⟨quotBetaN 1 x, ?_⟩
  have hr : r = 0 ∨ r = 1 := by omega
  rcases hr with rfl | rfl
  · exact Or.inl hx
  · exact Or.inr hx

/-! ### Proposition (value at 0): g k 0 = a k -/

theorem penney_zero_eq_comp (k : Nat) : g k zero = a k := by
  rw [g_eq_gGen_one]
  -- The orbit of 0: 0 → {0, 1+i}, 1+i → {-i, 1}, -i → {i}, i → {1}, 1 → {0}.
  have h0 : ∀ j, gGen 1 (j + 1) zero = gGen 1 j zero + gGen 1 j ⟨1, 1⟩ := by
    intro j
    have e := gGen_s0 1 j zero
    rw [show add (mul (betaN 1) zero) ⟨0, 0⟩ = zero by decide,
      show add zero (gammaN 1) = ⟨1, 1⟩ by decide] at e
    exact e
  have h11 : ∀ j, gGen 1 (j + 1) ⟨1, 1⟩ = gGen 1 j ⟨0, -1⟩ + gGen 1 j ⟨1, 0⟩ := by
    intro j
    have e := gGen_s0 1 j ⟨0, -1⟩
    rw [show add (mul (betaN 1) ⟨0, -1⟩) ⟨0, 0⟩ = ⟨1, 1⟩ by decide,
      show add ⟨0, -1⟩ (gammaN 1) = ⟨1, 0⟩ by decide] at e
    exact e
  have hm : ∀ j, gGen 1 (j + 1) ⟨0, -1⟩ = gGen 1 j ⟨0, 1⟩ := by
    intro j
    have e := one_s1 j ⟨0, 1⟩
    rw [show add (mul (betaN 1) ⟨0, 1⟩) ⟨1, 0⟩ = ⟨0, -1⟩ by decide] at e
    exact e
  have hi : ∀ j, gGen 1 (j + 1) ⟨0, 1⟩ = gGen 1 j ⟨1, 0⟩ := by
    intro j
    have e := one_s1 j ⟨1, 0⟩
    rw [show add (mul (betaN 1) ⟨1, 0⟩) ⟨1, 0⟩ = ⟨0, 1⟩ by decide] at e
    exact e
  have h1 : ∀ j, gGen 1 (j + 1) ⟨1, 0⟩ = gGen 1 j zero := by
    intro j
    have e := one_s1 j zero
    rw [show add (mul (betaN 1) zero) ⟨1, 0⟩ = ⟨1, 0⟩ by decide] at e
    exact e
  refine strong_ind (P := fun k => gGen 1 k zero = a k) (fun k ih => ?_) k
  match k with
  | 0 => simp only [gGen_zero]; decide
  | 1 => rw [h0 0]; simp only [gGen_zero]; decide
  | 2 => rw [h0 1, h0 0, h11 0]; simp only [gGen_zero]; decide
  | 3 => rw [h0 2, ih 2 (by omega), h11 1, hm 0, h1 0]; simp only [gGen_zero]; decide
  | 4 =>
    rw [h0 3, ih 3 (by omega), h11 2, hm 1, hi 0, h1 1, ih 1 (by omega)]
    simp only [gGen_zero]; decide
  | j + 5 =>
    rw [h0 (j + 4), h11 (j + 3), hm (j + 2), hi (j + 1), h1 j, h1 (j + 2)]
    rw [ih (j + 4) (by omega), ih (j + 2) (by omega), ih j (by omega)]
    show _ = a (j + 4) + a (j + 2) + a j
    omega

/-! ### The sequence a, extended by a_{-1} = a_{-2} = 0 -/

/-- aPrev1 m = a_{m-1}, with a_{-1} = 0. -/
def aPrev1 : Nat → Nat
  | 0 => 0
  | m + 1 => a m

/-- aPrev2 m = a_{m-2}, with a_{-2} = a_{-1} = 0. -/
def aPrev2 : Nat → Nat
  | 0 => 0
  | 1 => 0
  | m + 2 => a m

theorem a_mono_step (k : Nat) : a k ≤ a (k + 1) := by
  match k with
  | 0 | 1 | 2 | 3 => decide
  | m + 4 => simp [a]; omega

/-- a_{m+1} ≥ a_m + a_{m-2}. -/
theorem a_Q_le (m : Nat) : a m + aPrev2 m ≤ a (m + 1) := by
  match m with
  | 0 | 1 | 2 | 3 => decide
  | k + 4 =>
    show a (k + 4) + a (k + 2) ≤ a (k + 5)
    have h : a (k + 5) = a (k + 4) + a (k + 2) + a k := rfl
    omega

theorem aPrev2_succ (m : Nat) : aPrev2 (m + 1) = aPrev1 m := by
  cases m <;> rfl

/-- a_{m+2} ≥ a_{m+1} + a_{m-1}. -/
theorem a_A_le (m : Nat) : a (m + 1) + aPrev1 m ≤ a (m + 2) := by
  have h := a_Q_le (m + 1)
  rw [aPrev2_succ] at h
  exact h

/-- The recurrence a_{m+3} = a_{m+2} + a_m + a_{m-2}, valid for all m ≥ 0. -/
theorem a_rec3 (m : Nat) : a (m + 3) = a (m + 2) + a m + aPrev2 m := by
  match m with
  | 0 | 1 => decide
  | k + 2 => rfl

/-! ### The six patterns S, P, Q, A, B, F (Section 3, case n = 1) -/

/-- The six claims at level m for n = 1 (γ = 1 + i):
    S: x;  P: x, x+γ;  Q: x, x+γ-1;  A: x, x+1, x+γ;  B: x, x+γ-1, x+γ;  F: x, x+1, x+γ, x+1-γ. -/
private def SixBoundsOne (m : Nat) : Prop :=
  (∀ x : GaussInt, gGen 1 m x ≤ a m) ∧
  (∀ x : GaussInt, gGen 1 m x + gGen 1 m (add x (gammaN 1)) ≤ a (m + 1)) ∧
  (∀ x : GaussInt, gGen 1 m x + gGen 1 m (sub (add x (gammaN 1)) one) ≤ a m + aPrev2 m) ∧
  (∀ x : GaussInt, gGen 1 m x + gGen 1 m (add x one) + gGen 1 m (add x (gammaN 1)) ≤
    a (m + 1) + aPrev1 m) ∧
  (∀ x : GaussInt, gGen 1 m x + gGen 1 m (sub (add x (gammaN 1)) one) + gGen 1 m (add x (gammaN 1)) ≤
    a (m + 1) + aPrev1 m) ∧
  (∀ x : GaussInt, gGen 1 m x + gGen 1 m (add x one) + gGen 1 m (add x (gammaN 1)) +
    gGen 1 m (sub (add x one) (gammaN 1)) ≤ a (m + 2))

/-! #### Level 0: g_0 is the indicator of 0 and the points of each pattern are distinct -/

private theorem ind2 (p q : GaussInt) (hpq : p ≠ q) : gGen 1 0 p + gGen 1 0 q ≤ 1 := by
  rw [gGen_zero, gGen_zero]
  by_cases hp : p = zero
  · have hq : ¬q = zero := fun hq => hpq (hp.trans hq.symm)
    simp [hp, hq]
  · simp only [hp, ↓reduceIte]; split <;> omega

private theorem ind3 (p q r : GaussInt) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    gGen 1 0 p + gGen 1 0 q + gGen 1 0 r ≤ 1 := by
  by_cases hp : p = zero
  · have hq : ¬q = zero := fun hq => hpq (hp.trans hq.symm)
    have hr : ¬r = zero := fun hr => hpr (hp.trans hr.symm)
    rw [gGen_zero 1 p, gGen_zero 1 q, gGen_zero 1 r]; simp [hp, hq, hr]
  · have h := ind2 q r hqr
    rw [gGen_zero 1 p]; simp only [hp, ↓reduceIte]; omega

private theorem ind4 (p q r s : GaussInt) (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) :
    gGen 1 0 p + gGen 1 0 q + gGen 1 0 r + gGen 1 0 s ≤ 1 := by
  by_cases hp : p = zero
  · have hq : ¬q = zero := fun hq => hpq (hp.trans hq.symm)
    have hr : ¬r = zero := fun hr => hpr (hp.trans hr.symm)
    have hs : ¬s = zero := fun hs => hps (hp.trans hs.symm)
    rw [gGen_zero 1 p, gGen_zero 1 q, gGen_zero 1 r, gGen_zero 1 s]; simp [hp, hq, hr, hs]
  · have h := ind3 q r s hqr hqs hrs
    rw [gGen_zero 1 p]; simp only [hp, ↓reduceIte]; omega

private theorem distinct_one (x : GaussInt) :
    x ≠ add x one ∧ x ≠ add x (gammaN 1) ∧ x ≠ sub (add x (gammaN 1)) one ∧
    x ≠ sub (add x one) (gammaN 1) ∧ add x one ≠ add x (gammaN 1) ∧
    add x one ≠ sub (add x one) (gammaN 1) ∧ add x (gammaN 1) ≠ sub (add x one) (gammaN 1) ∧
    sub (add x (gammaN 1)) one ≠ add x (gammaN 1) := by
  cases x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro h; simp only [add, sub, gammaN, one, ext_iff] at h; omega

private theorem sixOne_zero : SixBoundsOne 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro x <;>
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := distinct_one x
  · rw [gGen_zero]; split <;> decide
  · exact ind2 _ _ d2
  · exact ind2 _ _ d3
  · exact ind3 _ _ _ d1 d2 d5
  · exact ind3 _ _ _ d3 d2 d8
  · exact ind4 _ _ _ _ d1 d2 d4 d5 d6 d7

/-! #### Children of the five points x, x+1, x+γ, x+γ-1, x+1-γ (table of Section 3.2) -/

private theorem children_r0 (m : Nat) (y x : GaussInt) (hx : x = add (mul (betaN 1) y) ⟨0, 0⟩) :
    gGen 1 (m + 1) x = gGen 1 m y + gGen 1 m (add y (gammaN 1)) ∧
    gGen 1 (m + 1) (add x one) = gGen 1 m y ∧
    gGen 1 (m + 1) (add x (gammaN 1)) =
      gGen 1 m (sub (add y one) (gammaN 1)) + gGen 1 m (add y one) ∧
    gGen 1 (m + 1) (sub (add x (gammaN 1)) one) = gGen 1 m (add y one) ∧
    gGen 1 (m + 1) (sub (add x one) (gammaN 1)) = gGen 1 m (add (sub y one) (gammaN 1)) := by
  subst hx
  have e2 : add (add (mul (betaN 1) y) ⟨0, 0⟩) one = add (mul (betaN 1) y) ⟨1, 0⟩ := by
    cases y; simp only [add, mul, betaN, one, ext_iff]; omega
  have e3 : add (add (mul (betaN 1) y) ⟨0, 0⟩) (gammaN 1) =
      add (mul (betaN 1) (add y one)) ⟨2, 0⟩ := by
    cases y; simp only [add, mul, betaN, gammaN, one, ext_iff]; omega
  have e4 : sub (add (add (mul (betaN 1) y) ⟨0, 0⟩) (gammaN 1)) one =
      add (mul (betaN 1) (add y one)) ⟨1, 0⟩ := by
    cases y; simp only [add, sub, mul, betaN, gammaN, one, ext_iff]; omega
  have e5 : sub (add (add (mul (betaN 1) y) ⟨0, 0⟩) one) (gammaN 1) =
      add (mul (betaN 1) (sub y one)) ⟨-1, 0⟩ := by
    cases y; simp only [add, sub, mul, betaN, gammaN, one, ext_iff]; omega
  refine ⟨gGen_s0 1 m y, ?_, ?_, ?_, ?_⟩
  · rw [e2]; exact one_s1 m y
  · rw [e3]; exact one_s2 m (add y one)
  · rw [e4]; exact one_s1 m (add y one)
  · rw [e5]; exact one_sm1 m (sub y one)

private theorem children_r1 (m : Nat) (y x : GaussInt) (hx : x = add (mul (betaN 1) y) ⟨1, 0⟩) :
    gGen 1 (m + 1) x = gGen 1 m y ∧
    gGen 1 (m + 1) (add x one) = gGen 1 m (sub y (gammaN 1)) + gGen 1 m y ∧
    gGen 1 (m + 1) (add x (gammaN 1)) = gGen 1 m (sub (add y one) (gammaN 1)) ∧
    gGen 1 (m + 1) (sub (add x (gammaN 1)) one) =
      gGen 1 m (sub (add y one) (gammaN 1)) + gGen 1 m (add y one) ∧
    gGen 1 (m + 1) (sub (add x one) (gammaN 1)) =
      gGen 1 m (sub y one) + gGen 1 m (add (sub y one) (gammaN 1)) := by
  subst hx
  have e2 : add (add (mul (betaN 1) y) ⟨1, 0⟩) one = add (mul (betaN 1) y) ⟨2, 0⟩ := by
    cases y; simp only [add, mul, betaN, one, ext_iff]; omega
  have e3 : add (add (mul (betaN 1) y) ⟨1, 0⟩) (gammaN 1) =
      add (mul (betaN 1) (add y one)) ⟨3, 0⟩ := by
    cases y; simp only [add, mul, betaN, gammaN, one, ext_iff]; omega
  have e4 : sub (add (add (mul (betaN 1) y) ⟨1, 0⟩) (gammaN 1)) one =
      add (mul (betaN 1) (add y one)) ⟨2, 0⟩ := by
    cases y; simp only [add, sub, mul, betaN, gammaN, one, ext_iff]; omega
  have e5 : sub (add (add (mul (betaN 1) y) ⟨1, 0⟩) one) (gammaN 1) =
      add (mul (betaN 1) (sub y one)) ⟨0, 0⟩ := by
    cases y; simp only [add, sub, mul, betaN, gammaN, one, ext_iff]; omega
  refine ⟨one_s1 m y, ?_, ?_, ?_, ?_⟩
  · rw [e2]; exact one_s2 m y
  · rw [e3]; exact one_s3 m (add y one)
  · rw [e4]; exact one_s2 m (add y one)
  · rw [e5]; exact gGen_s0 1 m (sub y one)

/-! #### Induction step: group the children into patterns (table of Section 3.2) -/

private theorem sixOne_step (m : Nat) (ih : SixBoundsOne m) : SixBoundsOne (m + 1) := by
  obtain ⟨hS, hP, hQ, hA, hB, hF⟩ := ih
  have hMono : a m ≤ a (m + 1) := a_mono_step m
  have hMono1 : a (m + 1) ≤ a (m + 1 + 1) := a_mono_step (m + 1)
  have hQle : a m + aPrev2 m ≤ a (m + 1) := a_Q_le m
  have hAle : a (m + 1) + aPrev1 m ≤ a (m + 1 + 1) := a_A_le m
  have hRec : a (m + 1 + 2) = a (m + 1 + 1) + a m + aPrev2 m := a_rec3 m
  have hP2 : aPrev2 (m + 1) = aPrev1 m := aPrev2_succ m
  have hP1 : aPrev1 (m + 1) = a m := rfl
  have h2 : a (m + 2) = a (m + 1 + 1) := rfl
  -- u = y + 1 - γ: u + γ = y + 1, u + γ - 1 = y
  have hu : ∀ y, add (sub (add y one) (gammaN 1)) (gammaN 1) = add y one ∧
      sub (add (sub (add y one) (gammaN 1)) (gammaN 1)) one = y := fun y => u_offsets 1 y
  -- (y - γ) + γ = y, (y - γ) + 1 = u
  have hyg := y_sub_gamma_offsets 1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro x <;> obtain ⟨y, hx | hx⟩ := decomp_one x
  -- S: ρ = 0 → P[y];  ρ = 1 → S[y]
  · rw [(children_r0 m y x hx).1]; exact hP y
  · rw [(children_r1 m y x hx).1]; exact Nat.le_trans (hS y) hMono
  -- P: ρ = 0 → F[y];  ρ = 1 → Q[u]
  · obtain ⟨c1, -, c3, -, -⟩ := children_r0 m y x hx
    rw [c1, c3]; have h := hF y; omega
  · obtain ⟨c1, -, c3, -, -⟩ := children_r1 m y x hx
    rw [c1, c3]; have h := hQ (sub (add y one) (gammaN 1)); rw [(hu y).2] at h; omega
  -- Q: ρ = 0 → A[y];  ρ = 1 → B[u]
  · obtain ⟨c1, -, -, c4, -⟩ := children_r0 m y x hx
    rw [c1, c4]; have h := hA y; omega
  · obtain ⟨c1, -, -, c4, -⟩ := children_r1 m y x hx
    rw [c1, c4]; have h := hB (sub (add y one) (gammaN 1)); rw [(hu y).2, (hu y).1] at h; omega
  -- A: ρ = 0 → F[y] + S[y];  ρ = 1 → A[y - γ] + S[y]
  · obtain ⟨c1, c2, c3, -, -⟩ := children_r0 m y x hx
    rw [c1, c2, c3]; have h := hF y; have h' := hS y; omega
  · obtain ⟨c1, c2, c3, -, -⟩ := children_r1 m y x hx
    rw [c1, c2, c3]; have h := hA (sub y (gammaN 1)); rw [(hyg y).2, (hyg y).1] at h
    have h' := hS y; omega
  -- B: ρ = 0 → F[y] + S[y + 1];  ρ = 1 → B[u] + S[u]
  · obtain ⟨c1, -, c3, c4, -⟩ := children_r0 m y x hx
    rw [c1, c3, c4]; have h := hF y; have h' := hS (add y one); omega
  · obtain ⟨c1, -, c3, c4, -⟩ := children_r1 m y x hx
    rw [c1, c3, c4]; have h := hB (sub (add y one) (gammaN 1)); rw [(hu y).2, (hu y).1] at h
    have h' := hS (sub (add y one) (gammaN 1)); omega
  -- F: ρ = 0 → F[y] + Q[y];  ρ = 1 → F[y - 1] + Q[u]
  · obtain ⟨c1, c2, c3, -, c5⟩ := children_r0 m y x hx
    rw [c1, c2, c3, c5]; have h := hF y; have h' := hQ y; rw [add_gamma_sub_one] at h'; omega
  · obtain ⟨c1, c2, c3, -, c5⟩ := children_r1 m y x hx
    rw [c1, c2, c3, c5]; have h := hF (sub y one); rw [sub_one_add_one] at h
    have h' := hQ (sub (add y one) (gammaN 1)); rw [(hu y).2] at h'; omega

private theorem sixOne_all (m : Nat) : SixBoundsOne m := by
  induction m with
  | zero => exact sixOne_zero
  | succ m ih => exact sixOne_step m ih

/-- Theorem (n = 1): for all k and all z ∈ Z[i], g k z ≤ g k 0. -/
theorem penney_max_multiplicity (k : Nat) (z : GaussInt) : g k z ≤ g k zero := by
  rw [penney_zero_eq_comp, g_eq_gGen_one]
  exact (sixOne_all k).1 z

/-! ===========================================================================
    PART II: Case n ≥ 2 (β_n = -n + i, digits {0, ..., n^2 + 1})
    =========================================================================== -/

/-- Number of compositions of k into parts {1, 3} (OEIS A000930):
    b_0 = b_1 = b_2 = 1, b_k = b_{k-1} + b_{k-3}. -/
def bSeq : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | k + 3 => bSeq (k + 2) + bSeq k

/-- Helper bPrev m = b_{m-1} with b_{-1} = 0 (used in statement I_m). -/
def bPrev : Nat → Nat
  | 0 => 0
  | m + 1 => bSeq m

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

theorem bSeq_sum_prev_bound (m : Nat) : bSeq m + bPrev m + bSeq (m + 1) = bSeq (m + 3) ∨
    bSeq m + bPrev m + bSeq (m + 1) ≤ bSeq (m + 3) := by
  right
  match m with
  | 0 | 1 => decide
  | k + 2 =>
    change bSeq (k + 2) + bSeq (k + 1) + bSeq (k + 3) ≤ bSeq (k + 5)
    have h1 : bSeq (k + 5) = bSeq (k + 4) + bSeq (k + 2) := rfl
    have h2 : bSeq (k + 4) = bSeq (k + 3) + bSeq (k + 1) := rfl
    omega

/-! ### Proposition: Zero Words for n ≥ 2 Give gGen n k 0 = bSeq k -/

theorem general_zero_eq_comp (n : Nat) (hn : n ≥ 2) (k : Nat) :
    gGen n k zero = bSeq k := by
  have hNpos : (normN n : Int) > 0 := normN_pos n
  have h2n_lt : 2 * (n : Int) < (normN n : Int) := by
    unfold normN
    have hsq : n * n ≥ 2 * n := Nat.mul_le_mul_right n hn
    omega
  have h1_lt : (1 : Int) < (normN n : Int) := by
    have : 2 * (n : Int) ≥ 4 := by omega
    omega
  refine strong_ind (P := fun k => gGen n k zero = bSeq k) (fun k ih => ?_) k
  match k with
  | 0 => simp [gGen_zero, bSeq]
  | 1 =>
    have h0 : zero = add (mul (betaN n) zero) ⟨0, 0⟩ := by simp [add, mul, zero]
    rw [h0, gGen_transition_dvd n 0 zero 0 (by simp)]
    simp only [Int.zero_ediv, subMulGamma, zero, gGen_zero, ext_iff]
    have h1 : ¬((0 - (n : Int) * (0 - 1) = 0) ∧ (0 - (0 - 1) = 0)) := by omega
    simp [bSeq]
  | 2 =>
    have h0 : zero = add (mul (betaN n) zero) ⟨0, 0⟩ := by simp [add, mul, zero]
    rw [h0, gGen_transition_dvd n 1 zero 0 (by simp)]
    simp only [Int.zero_ediv]
    have hs0 : subMulGamma n zero 0 = zero := by simp [subMulGamma, zero]
    have hs1 : subMulGamma n zero (-1) = add (mul (betaN n) one) ⟨2 * (n : Int), 0⟩ := by
      simp only [subMulGamma, zero, add, mul, betaN, one, ext_iff]; omega
    rw [show (0 : Int) - 1 = -1 from rfl, hs0, hs1, ih 1 (by omega)]
    have h2n_ndvd : (2 * (n : Int)) % (normN n : Int) ≠ 0 := by
      rw [Int.emod_eq_of_lt (by omega) h2n_lt]; omega
    rw [gGen_transition_ndvd n 0 one (2 * (n : Int)) h2n_ndvd]
    have h2n_div : (2 * (n : Int)) / (normN n : Int) = 0 := Int.ediv_eq_zero_of_lt (by omega) h2n_lt
    rw [h2n_div]
    have : subMulGamma n one 0 ≠ zero := by simp [subMulGamma, one, zero, ext_iff]
    simp [gGen_zero, this, bSeq]
  | m + 3 =>
    have h0 : zero = add (mul (betaN n) zero) ⟨0, 0⟩ := by simp [add, mul, zero]
    rw [h0, gGen_transition_dvd n (m + 2) zero 0 (by simp)]
    simp only [Int.zero_ediv]
    have hs0 : subMulGamma n zero 0 = zero := by simp [subMulGamma, zero]
    have hs1 : subMulGamma n zero (-1) = add (mul (betaN n) one) ⟨2 * (n : Int), 0⟩ := by
      simp only [subMulGamma, zero, add, mul, betaN, one, ext_iff]; omega
    rw [show (0 : Int) - 1 = -1 from rfl, hs0, hs1, ih (m + 2) (by omega)]
    have h2n_ndvd : (2 * (n : Int)) % (normN n : Int) ≠ 0 := by
      rw [Int.emod_eq_of_lt (by omega) h2n_lt]; omega
    rw [gGen_transition_ndvd n (m + 1) one (2 * (n : Int)) h2n_ndvd]
    have h2n_div : (2 * (n : Int)) / (normN n : Int) = 0 := Int.ediv_eq_zero_of_lt (by omega) h2n_lt
    rw [h2n_div]
    have h1_eq : subMulGamma n one 0 = add (mul (betaN n) zero) ⟨1, 0⟩ := by
      simp [subMulGamma, one, zero, add, mul]
    rw [h1_eq]
    have h1_ndvd : (1 : Int) % (normN n : Int) ≠ 0 := by
      rw [Int.emod_eq_of_lt (by omega) h1_lt]; omega
    rw [gGen_transition_ndvd n m zero 1 h1_ndvd]
    have h1_div : (1 : Int) / (normN n : Int) = 0 := Int.ediv_eq_zero_of_lt (by omega) h1_lt
    rw [h1_div, hs0, ih m (by omega)]
    rfl

/-! ### The six patterns S, P, Q, I, A, B (Section 3, case n ≥ 2) -/

/-- The six statements (S_m, P_m, Q_m, I_m, A_m, B_m) at level m for base β_n = -n + i. -/
private def SixBounds (n m : Nat) : Prop :=
  (∀ x : GaussInt, gGen n m x ≤ bSeq m) ∧
  (∀ x : GaussInt, gGen n m x + gGen n m (add x (gammaN n)) ≤ bSeq (m + 1)) ∧
  (∀ x : GaussInt, gGen n m x + gGen n m (sub (add x (gammaN n)) one) ≤ bSeq (m + 1)) ∧
  (∀ x : GaussInt, gGen n m x + gGen n m (add x one) ≤ bSeq m + bPrev m) ∧
  (∀ x : GaussInt, gGen n m x + gGen n m (add x one) + gGen n m (add x (gammaN n)) ≤ bSeq (m + 2)) ∧
  (∀ x : GaussInt, gGen n m x + gGen n m (sub (add x (gammaN n)) one) + gGen n m (add x (gammaN n)) ≤ bSeq (m + 2))

private theorem sixBounds_zero (n : Nat) (hn : n ≥ 2) : SixBounds n 0 := by
  have h1 : ∀ x : GaussInt, x ≠ add x one := by
    intro x h; cases x; simp [add, one, ext_iff] at h; omega
  have h2 : ∀ x : GaussInt, x ≠ add x (gammaN n) := by
    intro x h; cases x; simp [add, gammaN, ext_iff] at h; omega
  have h3 : ∀ x : GaussInt, x ≠ sub (add x (gammaN n)) one := by
    intro x h; cases x; simp [add, sub, gammaN, one, ext_iff] at h; omega
  have h4 : ∀ x : GaussInt, add x one ≠ add x (gammaN n) := by
    intro x h; cases x; simp [add, gammaN, one, ext_iff] at h; omega
  have h5 : ∀ x : GaussInt, sub (add x (gammaN n)) one ≠ add x (gammaN n) := by
    intro x h; cases x; simp [add, sub, gammaN, one, ext_iff] at h; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; rw [gGen_zero]; split <;> decide
  · intro x; rw [gGen_zero, gGen_zero]
    by_cases hx : x = zero
    · subst hx
      have hne : add zero (gammaN n) ≠ zero := fun h => h2 zero h.symm
      simp [hne, bSeq]
    · simp only [hx, ↓reduceIte, Nat.zero_add]; split <;> decide
  · intro x; rw [gGen_zero, gGen_zero]
    by_cases hx : x = zero
    · subst hx
      have hne : sub (add zero (gammaN n)) one ≠ zero := fun h => h3 zero h.symm
      simp [hne, bSeq]
    · simp only [hx, ↓reduceIte, Nat.zero_add]; split <;> decide
  · intro x; rw [gGen_zero, gGen_zero]
    by_cases hx : x = zero
    · subst hx
      have hne : add zero one ≠ zero := fun h => h1 zero h.symm
      simp [hne, bSeq, bPrev]
    · simp only [hx, ↓reduceIte, Nat.zero_add]; split <;> decide
  · intro x; rw [gGen_zero, gGen_zero, gGen_zero]
    by_cases hx : x = zero
    · subst hx
      have ha : add zero one ≠ zero := fun h => h1 zero h.symm
      have hb : add zero (gammaN n) ≠ zero := fun h => h2 zero h.symm
      simp [ha, hb, bSeq]
    · by_cases hx1 : add x one = zero
      · have hb : add x (gammaN n) ≠ zero := fun h => h4 x (hx1.trans h.symm)
        simp [hx, hx1, hb, bSeq]
      · simp only [hx, hx1, ↓reduceIte, Nat.zero_add]; split <;> decide
  · intro x; rw [gGen_zero, gGen_zero, gGen_zero]
    by_cases hx : x = zero
    · subst hx
      have ha : sub (add zero (gammaN n)) one ≠ zero := fun h => h3 zero h.symm
      have hb : add zero (gammaN n) ≠ zero := fun h => h2 zero h.symm
      simp [ha, hb, bSeq]
    · by_cases hx1 : sub (add x (gammaN n)) one = zero
      · have hb : add x (gammaN n) ≠ zero := fun h => h5 x (hx1.trans h.symm)
        simp [hx, hx1, hb, bSeq]
      · simp only [hx, hx1, ↓reduceIte, Nat.zero_add]; split <;> decide

/-- Helper rewriting the 4 offsets x, x+1, x+γ, x+γ-1 into β_n * u + s form. -/
private theorem offset_repr (n : Nat) (y : GaussInt) (ρ : Int) :
    let x := add (mul (betaN n) y) ⟨ρ, 0⟩
    add x one = add (mul (betaN n) y) ⟨ρ + 1, 0⟩ ∧
    add x (gammaN n) = add (mul (betaN n) (add y one)) ⟨ρ + 2 * (n : Int), 0⟩ ∧
    sub (add x (gammaN n)) one = add (mul (betaN n) (add y one)) ⟨ρ + 2 * (n : Int) - 1, 0⟩ := by
  cases y with | mk y1 y2 =>
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [add, sub, mul, betaN, gammaN, one, ext_iff, Int.mul_add, Int.mul_one, Int.one_mul, Int.add_zero, Int.sub_zero]
    constructor <;> first | trivial | omega


private theorem h2n_lt_normN (n : Nat) (hn : n ≥ 2) : 2 * (n : Int) < (normN n : Int) := by
  unfold normN
  have hsq : n * n ≥ 2 * n := Nat.mul_le_mul_right n hn
  omega

/-- Children evaluation for all 6 residue ranges of ρ = remBetaN n x (uses 2n < N, so n ≥ 2). -/
private theorem children_eval (n m : Nat) (hn : n ≥ 2) (x : GaussInt) :
    let y := quotBetaN n x
    let u := sub (add y one) (gammaN n)
    let N := (normN n : Int)
    let ρ := remBetaN n x
    (ρ = 0 →
      gGen n (m + 1) x = gGen n m y + gGen n m (add y (gammaN n)) ∧
      gGen n (m + 1) (add x one) = gGen n m y ∧
      gGen n (m + 1) (add x (gammaN n)) = gGen n m (add y one) ∧
      gGen n (m + 1) (sub (add x (gammaN n)) one) = gGen n m (add y one)) ∧
    (1 ≤ ρ ∧ ρ ≤ N - 2 * (n : Int) - 1 →
      gGen n (m + 1) x = gGen n m y ∧
      gGen n (m + 1) (add x one) = gGen n m y ∧
      gGen n (m + 1) (add x (gammaN n)) = gGen n m (add y one) ∧
      gGen n (m + 1) (sub (add x (gammaN n)) one) = gGen n m (add y one)) ∧
    (ρ = N - 2 * (n : Int) →
      gGen n (m + 1) x = gGen n m y ∧
      gGen n (m + 1) (add x one) = gGen n m y ∧
      gGen n (m + 1) (add x (gammaN n)) = gGen n m u + gGen n m (add y one) ∧
      gGen n (m + 1) (sub (add x (gammaN n)) one) = gGen n m (add y one)) ∧
    (ρ = N - 2 * (n : Int) + 1 →
      gGen n (m + 1) x = gGen n m y ∧
      gGen n (m + 1) (add x one) = gGen n m y ∧
      gGen n (m + 1) (add x (gammaN n)) = gGen n m u ∧
      gGen n (m + 1) (sub (add x (gammaN n)) one) = gGen n m u + gGen n m (add y one)) ∧
    (N - 2 * (n : Int) + 2 ≤ ρ ∧ ρ ≤ N - 2 →
      gGen n (m + 1) x = gGen n m y ∧
      gGen n (m + 1) (add x one) = gGen n m y ∧
      gGen n (m + 1) (add x (gammaN n)) = gGen n m u ∧
      gGen n (m + 1) (sub (add x (gammaN n)) one) = gGen n m u) ∧
    (ρ = N - 1 →
      gGen n (m + 1) x = gGen n m y ∧
      gGen n (m + 1) (add x one) = gGen n m (sub y (gammaN n)) + gGen n m y ∧
      gGen n (m + 1) (add x (gammaN n)) = gGen n m u ∧
      gGen n (m + 1) (sub (add x (gammaN n)) one) = gGen n m u) := by
  have h2n_lt : 2 * (n : Int) < (normN n : Int) := h2n_lt_normN n hn
  have hN_ge_5 : (normN n : Int) ≥ 5 := by omega
  have hx_eq := z_eq_betaN_mul_quot_add_rem n x
  have hρ_b := remBetaN_bounds n x
  generalize hy_eq : quotBetaN n x = y at hx_eq
  generalize hρ_eq : remBetaN n x = ρ at hx_eq hρ_b
  have hoff := offset_repr n y ρ
  dsimp only at hoff
  rw [← hx_eq] at hoff
  rcases hoff with ⟨hx1, hxg, hxg1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hρ0
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hx_eq, hρ0]; exact gGen_s0 n m y
    · rw [hx1, hρ0]; exact gGen_ltN n m y 1 (by omega) (by omega)
    · rw [hxg, hρ0]; exact gGen_ltN n m (add y one) (0 + 2 * (n : Int)) (by omega) (by omega)
    · rw [hxg1, hρ0]; exact gGen_ltN n m (add y one) (0 + 2 * (n : Int) - 1) (by omega) (by omega)
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hx_eq]; exact gGen_ltN n m y ρ (by omega) (by omega)
    · rw [hx1]; exact gGen_ltN n m y (ρ + 1) (by omega) (by omega)
    · rw [hxg]; exact gGen_ltN n m (add y one) (ρ + 2 * (n : Int)) (by omega) (by omega)
    · rw [hxg1]; exact gGen_ltN n m (add y one) (ρ + 2 * (n : Int) - 1) (by omega) (by omega)
  · intro hρ
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hx_eq]; exact gGen_ltN n m y ρ (by omega) (by omega)
    · rw [hx1]; exact gGen_ltN n m y (ρ + 1) (by omega) (by omega)
    · rw [hxg, show ρ + 2 * (n : Int) = (normN n : Int) by omega]; exact gGen_eqN n m (add y one)
    · rw [hxg1]; exact gGen_ltN n m (add y one) (ρ + 2 * (n : Int) - 1) (by omega) (by omega)
  · intro hρ
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hx_eq]; exact gGen_ltN n m y ρ (by omega) (by omega)
    · rw [hx1]; exact gGen_ltN n m y (ρ + 1) (by omega) (by omega)
    · rw [hxg]; exact gGen_gtN n m (add y one) (ρ + 2 * (n : Int)) (by omega) (by omega)
    · rw [hxg1, show ρ + 2 * (n : Int) - 1 = (normN n : Int) by omega]; exact gGen_eqN n m (add y one)
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hx_eq]; exact gGen_ltN n m y ρ (by omega) (by omega)
    · rw [hx1]; exact gGen_ltN n m y (ρ + 1) (by omega) (by omega)
    · rw [hxg]; exact gGen_gtN n m (add y one) (ρ + 2 * (n : Int)) (by omega) (by omega)
    · rw [hxg1]; exact gGen_gtN n m (add y one) (ρ + 2 * (n : Int) - 1) (by omega) (by omega)
  · intro hρ
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hx_eq]; exact gGen_ltN n m y ρ (by omega) (by omega)
    · rw [hx1, show ρ + 1 = (normN n : Int) by omega]; exact gGen_eqN n m y
    · rw [hxg]; exact gGen_gtN n m (add y one) (ρ + 2 * (n : Int)) (by omega) (by omega)
    · rw [hxg1]; exact gGen_gtN n m (add y one) (ρ + 2 * (n : Int) - 1) (by omega) (by omega)

private theorem range_split (n : Nat) (x : GaussInt) :
    let ρ := remBetaN n x
    let N := (normN n : Int)
    ρ = 0 ∨ (1 ≤ ρ ∧ ρ ≤ N - 2 * (n : Int) - 1) ∨ ρ = N - 2 * (n : Int) ∨
    ρ = N - 2 * (n : Int) + 1 ∨ (N - 2 * (n : Int) + 2 ≤ ρ ∧ ρ ≤ N - 2) ∨ ρ = N - 1 := by
  have := remBetaN_bounds n x; omega

private theorem sixBounds_step (n m : Nat) (hn : n ≥ 2) (ih : SixBounds n m) :
    SixBounds n (m + 1) := by
  rcases ih with ⟨hS, hP, hQ, hI, hA, hB⟩
  have hMono : bSeq m ≤ bSeq (m + 1) := bSeq_mono_step m
  have hI_b : bSeq m + bPrev m ≤ bSeq (m + 2) := bSeq_I_bound m
  have h2b1 : 2 * bSeq (m + 1) ≤ bSeq (m + 3) := bSeq_double_bound m
  have hIQ : bSeq m + bPrev m + bSeq (m + 1) ≤ bSeq (m + 3) := by
    rcases bSeq_sum_prev_bound m with h | h <;> omega
  have hRec3 : bSeq (m + 3) = bSeq (m + 2) + bSeq m := rfl
  have hMono1 : bSeq (m + 1) ≤ bSeq (m + 2) := bSeq_mono_step (m + 1)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  -- (S_{m+1})
  · intro x
    obtain ⟨c0, c1, c2, c3, c4, c5⟩ := children_eval n m hn x
    rcases range_split n x with h | h | h | h | h | h
    · rw [(c0 h).1]; exact hP _
    · rw [(c1 h).1]; exact Nat.le_trans (hS _) hMono
    · rw [(c2 h).1]; exact Nat.le_trans (hS _) hMono
    · rw [(c3 h).1]; exact Nat.le_trans (hS _) hMono
    · rw [(c4 h).1]; exact Nat.le_trans (hS _) hMono
    · rw [(c5 h).1]; exact Nat.le_trans (hS _) hMono
  -- (P_{m+1})
  · intro x
    change _ ≤ bSeq (m + 2)
    obtain ⟨c0, c1, c2, c3, c4, c5⟩ := children_eval n m hn x
    generalize hy : quotBetaN n x = y at c0 c1 c2 c3 c4 c5
    generalize hu : sub (add y one) (gammaN n) = u at c0 c1 c2 c3 c4 c5
    have ⟨hu1, hu2⟩ := u_offsets n y
    rw [hu] at hu1 hu2
    rcases range_split n x with h | h | h | h | h | h
    · rw [(c0 h).1, (c0 h).2.2.1]; have ha := hA y; clear c0 c1 c2 c3 c4 c5; omega
    · rw [(c1 h).1, (c1 h).2.2.1]; exact Nat.le_trans (hI y) hI_b
    · rw [(c2 h).1, (c2 h).2.2.1]; have hb := hB u; rw [hu2, hu1] at hb; clear c0 c1 c2 c3 c4 c5; omega
    · rw [(c3 h).1, (c3 h).2.2.1]; have hq := hQ u; rw [hu2] at hq; clear c0 c1 c2 c3 c4 c5; omega
    · rw [(c4 h).1, (c4 h).2.2.1]; have hq := hQ u; rw [hu2] at hq; clear c0 c1 c2 c3 c4 c5; omega
    · rw [(c5 h).1, (c5 h).2.2.1]; have hq := hQ u; rw [hu2] at hq; clear c0 c1 c2 c3 c4 c5; omega
  -- (Q_{m+1})
  · intro x
    change _ ≤ bSeq (m + 2)
    obtain ⟨c0, c1, c2, c3, c4, c5⟩ := children_eval n m hn x
    generalize hy : quotBetaN n x = y at c0 c1 c2 c3 c4 c5
    generalize hu : sub (add y one) (gammaN n) = u at c0 c1 c2 c3 c4 c5
    have ⟨hu1, hu2⟩ := u_offsets n y
    rw [hu] at hu1 hu2
    rcases range_split n x with h | h | h | h | h | h
    · rw [(c0 h).1, (c0 h).2.2.2]; have ha := hA y; clear c0 c1 c2 c3 c4 c5; omega
    · rw [(c1 h).1, (c1 h).2.2.2]; exact Nat.le_trans (hI y) hI_b
    · rw [(c2 h).1, (c2 h).2.2.2]; exact Nat.le_trans (hI y) hI_b
    · rw [(c3 h).1, (c3 h).2.2.2]; have hb := hB u; rw [hu2, hu1] at hb; clear c0 c1 c2 c3 c4 c5; omega
    · rw [(c4 h).1, (c4 h).2.2.2]; have hq := hQ u; rw [hu2] at hq; clear c0 c1 c2 c3 c4 c5; omega
    · rw [(c5 h).1, (c5 h).2.2.2]; have hq := hQ u; rw [hu2] at hq; clear c0 c1 c2 c3 c4 c5; omega
  -- (I_{m+1})
  · intro x
    change _ ≤ bSeq (m + 1) + bSeq m
    obtain ⟨c0, c1, c2, c3, c4, c5⟩ := children_eval n m hn x
    generalize hy : quotBetaN n x = y at c0 c1 c2 c3 c4 c5
    have ⟨hy1, _⟩ := y_sub_gamma_offsets n y
    rcases range_split n x with h | h | h | h | h | h
    · rw [(c0 h).1, (c0 h).2.1]; exact Nat.add_le_add (hP y) (hS y)
    · rw [(c1 h).1, (c1 h).2.1]; exact Nat.add_le_add (Nat.le_trans (hS y) hMono) (hS y)
    · rw [(c2 h).1, (c2 h).2.1]; exact Nat.add_le_add (Nat.le_trans (hS y) hMono) (hS y)
    · rw [(c3 h).1, (c3 h).2.1]; exact Nat.add_le_add (Nat.le_trans (hS y) hMono) (hS y)
    · rw [(c4 h).1, (c4 h).2.1]; exact Nat.add_le_add (Nat.le_trans (hS y) hMono) (hS y)
    · rw [(c5 h).1, (c5 h).2.1]
      have hp := hP (sub y (gammaN n)); rw [hy1] at hp
      have hs := hS y
      clear c0 c1 c2 c3 c4 c5; omega
  -- (A_{m+1})
  · intro x
    change _ ≤ bSeq (m + 3)
    obtain ⟨c0, c1, c2, c3, c4, c5⟩ := children_eval n m hn x
    generalize hy : quotBetaN n x = y at c0 c1 c2 c3 c4 c5
    generalize hu : sub (add y one) (gammaN n) = u at c0 c1 c2 c3 c4 c5
    have ⟨hu1, hu2⟩ := u_offsets n y
    rw [hu] at hu1 hu2
    have ⟨hy1, _⟩ := y_sub_gamma_offsets n y
    rcases range_split n x with h | h | h | h | h | h
    · rw [(c0 h).1, (c0 h).2.1, (c0 h).2.2.1]; have ha := hA y; have hs := hS y; clear c0 c1 c2 c3 c4 c5; omega
    · rw [(c1 h).1, (c1 h).2.1, (c1 h).2.2.1]; have hi := hI y; have hs := hS y; clear c0 c1 c2 c3 c4 c5; omega
    · rw [(c2 h).1, (c2 h).2.1, (c2 h).2.2.1]; have hb := hB u; rw [hu2, hu1] at hb; have hs := hS y; clear c0 c1 c2 c3 c4 c5; omega
    · rw [(c3 h).1, (c3 h).2.1, (c3 h).2.2.1]; have hq := hQ u; rw [hu2] at hq; have hs := hS y; clear c0 c1 c2 c3 c4 c5; omega
    · rw [(c4 h).1, (c4 h).2.1, (c4 h).2.2.1]; have hq := hQ u; rw [hu2] at hq; have hs := hS y; clear c0 c1 c2 c3 c4 c5; omega
    · rw [(c5 h).1, (c5 h).2.1, (c5 h).2.2.1]
      have h1 := hP (sub y (gammaN n)); rw [hy1] at h1
      have h2 := hQ u; rw [hu2] at h2
      clear c0 c1 c2 c3 c4 c5; omega
  -- (B_{m+1})
  · intro x
    change _ ≤ bSeq (m + 3)
    obtain ⟨c0, c1, c2, c3, c4, c5⟩ := children_eval n m hn x
    generalize hy : quotBetaN n x = y at c0 c1 c2 c3 c4 c5
    generalize hu : sub (add y one) (gammaN n) = u at c0 c1 c2 c3 c4 c5
    have ⟨hu1, hu2⟩ := u_offsets n y
    rw [hu] at hu1 hu2
    rcases range_split n x with h | h | h | h | h | h
    · rw [(c0 h).1, (c0 h).2.2.2, (c0 h).2.2.1]
      have h1 := hI y
      have h2 := hQ (add y one)
      have hq_eq : sub (add (add y one) (gammaN n)) one = add y (gammaN n) := by
        cases y; simp only [add, sub, gammaN, one, ext_iff]; omega
      rw [hq_eq] at h2
      clear c0 c1 c2 c3 c4 c5; omega
    · rw [(c1 h).1, (c1 h).2.2.2, (c1 h).2.2.1]; have h1 := hI y; have h2 := hS (add y one); clear c0 c1 c2 c3 c4 c5; omega
    · rw [(c2 h).1, (c2 h).2.2.2, (c2 h).2.2.1]
      have h1 := hI y
      have h2 := hP u; rw [hu1] at h2
      clear c0 c1 c2 c3 c4 c5; omega
    · rw [(c3 h).1, (c3 h).2.2.2, (c3 h).2.2.1]
      have h1 := hQ u; rw [hu2] at h1
      have h2 := hP u; rw [hu1] at h2
      clear c0 c1 c2 c3 c4 c5; omega
    · rw [(c4 h).1, (c4 h).2.2.2, (c4 h).2.2.1]
      have h1 := hQ u; rw [hu2] at h1
      have h2 := hS u
      clear c0 c1 c2 c3 c4 c5; omega
    · rw [(c5 h).1, (c5 h).2.2.2, (c5 h).2.2.1]
      have h1 := hQ u; rw [hu2] at h1
      have h2 := hS u
      clear c0 c1 c2 c3 c4 c5; omega

private theorem sixBounds_all (n : Nat) (hn : n ≥ 2) (m : Nat) : SixBounds n m := by
  induction m with
  | zero => exact sixBounds_zero n hn
  | succ m ih => exact sixBounds_step n m hn ih

/-- Main theorem for n ≥ 2 (Section 3):
    For every n ≥ 2, every k : Nat, and every Gaussian integer z ∈ Z[i],
    gGen n k z ≤ gGen n k 0 = bSeq k. -/
theorem general_max_multiplicity (n : Nat) (hn : n ≥ 2) (k : Nat) (z : GaussInt) :
    gGen n k z ≤ gGen n k zero := by
  rw [general_zero_eq_comp n hn k]
  exact (sixBounds_all n hn k).1 z


end RedundantPenney

-- Axiom audit: no sorry, no native_decide, only the standard Lean axioms
#print axioms RedundantPenney.penney_zero_eq_comp
#print axioms RedundantPenney.penney_max_multiplicity
#print axioms RedundantPenney.general_zero_eq_comp
#print axioms RedundantPenney.general_max_multiplicity
