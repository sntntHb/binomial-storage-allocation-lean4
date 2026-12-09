/-
  FORM-22041: Binomial Model of Distributed Storage Allocation
  (Open Question from Concluding Remarks of Alon–Frankl–Huang–Rödl–Ruciński–Sudakov,
   "Large matchings in uniform hypergraphs and the conjectures of Erdős and Samuels",
   arXiv:1107.1219, J. Combin. Theory Ser. A 119(6), 2012, pp. 1200–1215)

  100% standalone pure Lean 4 (Init-only, zero external imports, zero custom axioms,
  complete first-principles proofs).

  Main Theorems proved from first principles:
  1. `minimal_spreading_optimal_T1`:
     For T = 1, all n ≥ 1, all p ∈ [0, 1], and all nonnegative allocations x with ∑ x_i ≤ 1,
     Pr_p(∑ x_i ξ_i ≥ 1) ≤ p = 1 - (1 - p)^1.
  2. `minimal_spreading_optimal`:
     For all integers T ≥ 1, all n ≥ T, all p ∈ [0, 1/(4T)], and all nonnegative allocations
     x_1, ..., x_n with ∑ x_i ≤ T,
     Pr_p(∑ x_i ξ_i ≥ 1) ≤ 1 - (1 - p)^T.
     This improves Leong–Dimakis–Ho's O(1/n^2) bound to an optimal-order O(1/T) threshold
     completely independent of n.
  3. `minimal_spreading_attains`:
     The minimal spreading allocation (T copies of 1 and n - T copies of 0) has total
     budget T and achieves recovery probability exactly 1 - (1 - p)^T.
  4. `minimal_spreading_fails_above_threshold`:
     Sharp asymptotic converse: for every integer T ≥ 2 and every p ∈ (1/T, 1),
     there exists k ≥ 1 such that the uniform allocation of weight 1/k on n = k * T nodes
     (total budget T) achieves recovery probability strictly greater than 1 - (1 - p)^T.
  5. `probGe_eq_subsetSum`:
     First-principles equivalence between the recursive definition `probGe` and the
     explicit sum over all 2^n subsets R ⊆ {0, ..., n-1}.
-/

namespace BinomialStorage

-- ============================================================================
-- Section 1: Exact Rational Arithmetic (Q) from First Principles
-- ============================================================================

structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

def qZero : Q := ⟨0, 1, by omega⟩
def qOne  : Q := ⟨1, 1, by omega⟩
def qOfNat (n : Nat) : Q := ⟨(n : Int), 1, by omega⟩
def qOfInt (z : Int) : Q := ⟨z, 1, by omega⟩

def qEq (a b : Q) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)
def qLe (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def qLt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

infix:50 " ≈ " => qEq
infix:50 " ≼ " => qLe
infix:50 " ≺ " => qLt

instance (a b : Q) : Decidable (a ≈ b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))
instance (a b : Q) : Decidable (a ≼ b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))
instance (a b : Q) : Decidable (a ≺ b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

def qAdd (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int),
   a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def qNeg (a : Q) : Q := ⟨-a.num, a.den, a.den_pos⟩

def qSub (a b : Q) : Q := qAdd a (qNeg b)

def qMul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qPow (a : Q) : Nat → Q
  | 0 => qOne
  | n + 1 => qMul a (qPow a n)

def qMin (a b : Q) : Q := if a ≼ b then a else b

theorem qDen_pos_int (a : Q) : (0 : Int) < (a.den : Int) := by
  have := a.den_pos; omega

-- Equivalence relation properties
theorem qEq_refl (a : Q) : a ≈ a := rfl

theorem qEq_symm {a b : Q} (h : a ≈ b) : b ≈ a := h.symm

theorem qEq_trans {a b c : Q} (h1 : a ≈ b) (h2 : b ≈ c) : a ≈ c := by
  unfold qEq at *
  have hb : (0 : Int) < (b.den : Int) := qDen_pos_int b
  have hmul : (a.num * (c.den : Int)) * (b.den : Int) =
              (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_right_comm]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_right_comm]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by rw [Int.mul_right_comm]
  exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hb) hmul

-- Order properties
theorem qLe_refl (a : Q) : a ≼ a := Int.le_refl _

theorem qLe_of_eq {a b : Q} (h : a ≈ b) : a ≼ b := by
  unfold qLe; unfold qEq at h; omega

theorem qLe_antisymm {a b : Q} (h1 : a ≼ b) (h2 : b ≼ a) : a ≈ b := by
  unfold qEq; unfold qLe at h1 h2; omega

theorem qLe_trans {a b c : Q} (h1 : a ≼ b) (h2 : b ≼ c) : a ≼ c := by
  unfold qLe at *
  have hb : (0 : Int) < (b.den : Int) := qDen_pos_int b
  have ha : (0 : Int) ≤ (a.den : Int) := by omega
  have hc : (0 : Int) ≤ (c.den : Int) := by omega
  have h1' : (a.num * (b.den : Int)) * (c.den : Int) ≤
             (b.num * (a.den : Int)) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 hc
  have h2' : (b.num * (c.den : Int)) * (a.den : Int) ≤
             (c.num * (b.den : Int)) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 ha
  have h3 : (a.num * (c.den : Int)) * (b.den : Int) ≤
            (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_right_comm]
      _ ≤ (b.num * (a.den : Int)) * (c.den : Int) := h1'
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_right_comm]
      _ ≤ (c.num * (b.den : Int)) * (a.den : Int) := h2'
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by rw [Int.mul_right_comm]
  exact Int.le_of_mul_le_mul_right h3 hb

theorem qLe_of_lt {a b : Q} (h : a ≺ b) : a ≼ b := by
  unfold qLe; unfold qLt at h; omega

theorem qLt_of_le_of_lt {a b c : Q} (h1 : a ≼ b) (h2 : b ≺ c) : a ≺ c := by
  unfold qLt qLe at *
  have hb : (0 : Int) < (b.den : Int) := qDen_pos_int b
  have ha : (0 : Int) < (a.den : Int) := qDen_pos_int a
  have hc : (0 : Int) < (c.den : Int) := qDen_pos_int c
  have h1' : (a.num * (b.den : Int)) * (c.den : Int) ≤
             (b.num * (a.den : Int)) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hc)
  have h2' : (b.num * (c.den : Int)) * (a.den : Int) <
             (c.num * (b.den : Int)) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right h2 ha
  have h3 : (a.num * (c.den : Int)) * (b.den : Int) <
            (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_right_comm]
      _ ≤ (b.num * (a.den : Int)) * (c.den : Int) := h1'
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_right_comm]
      _ < (c.num * (b.den : Int)) * (a.den : Int) := h2'
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by rw [Int.mul_right_comm]
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hb)

theorem qLt_of_lt_of_le {a b c : Q} (h1 : a ≺ b) (h2 : b ≼ c) : a ≺ c := by
  unfold qLt qLe at *
  have hb : (0 : Int) < (b.den : Int) := qDen_pos_int b
  have ha : (0 : Int) < (a.den : Int) := qDen_pos_int a
  have hc : (0 : Int) < (c.den : Int) := qDen_pos_int c
  have h1' : (a.num * (b.den : Int)) * (c.den : Int) <
             (b.num * (a.den : Int)) * (c.den : Int) :=
    Int.mul_lt_mul_of_pos_right h1 hc
  have h2' : (b.num * (c.den : Int)) * (a.den : Int) ≤
             (c.num * (b.den : Int)) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt ha)
  have h3 : (a.num * (c.den : Int)) * (b.den : Int) <
            (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_right_comm]
      _ < (b.num * (a.den : Int)) * (c.den : Int) := h1'
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_right_comm]
      _ ≤ (c.num * (b.den : Int)) * (a.den : Int) := h2'
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by rw [Int.mul_right_comm]
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hb)

theorem qLe_total (a b : Q) : a ≼ b ∨ b ≼ a := by
  unfold qLe; omega

theorem qNot_le_iff_lt {a b : Q} : ¬(a ≼ b) ↔ b ≺ a := by
  unfold qLe qLt; omega

theorem qZero_le_iff {a : Q} : qZero ≼ a ↔ 0 ≤ a.num := by
  unfold qLe qZero; simp

theorem qZero_lt_iff {a : Q} : qZero ≺ a ↔ 0 < a.num := by
  unfold qLt qZero; simp

-- Basic ring laws up to ≈
theorem qAdd_comm (a b : Q) : qAdd a b ≈ qAdd b a := by
  unfold qEq qAdd; simp [Int.natCast_mul, Int.add_comm, Int.mul_comm]

theorem qAdd_assoc (a b c : Q) : qAdd (qAdd a b) c ≈ qAdd a (qAdd b c) := by
  unfold qEq qAdd
  simp only [Int.natCast_mul, Int.add_mul, Int.mul_assoc]
  ac_rfl

theorem qAdd_zero (a : Q) : qAdd a qZero ≈ a := by
  unfold qEq qAdd qZero; simp

theorem qZero_add (a : Q) : qAdd qZero a ≈ a := by
  unfold qEq qAdd qZero; simp

theorem qMul_comm (a b : Q) : qMul a b ≈ qMul b a := by
  unfold qEq qMul; simp only [Int.natCast_mul]; ac_rfl

theorem qMul_assoc (a b c : Q) : qMul (qMul a b) c ≈ qMul a (qMul b c) := by
  unfold qEq qMul; simp only [Int.natCast_mul]; ac_rfl

theorem qMul_one (a : Q) : qMul a qOne ≈ a := by
  unfold qEq qMul qOne; simp

theorem qOne_mul (a : Q) : qMul qOne a ≈ a := by
  unfold qEq qMul qOne; simp

theorem qMul_zero (a : Q) : qMul a qZero ≈ qZero := by
  unfold qEq qMul qZero; simp

theorem qZero_mul (a : Q) : qMul qZero a ≈ qZero := by
  unfold qEq qMul qZero; simp

theorem qMul_add (a b c : Q) : qMul a (qAdd b c) ≈ qAdd (qMul a b) (qMul a c) := by
  unfold qEq qMul qAdd
  simp only [Int.natCast_mul, Int.mul_add, Int.add_mul, Int.mul_assoc]
  ac_rfl

theorem qAdd_mul (a b c : Q) : qMul (qAdd a b) c ≈ qAdd (qMul a c) (qMul b c) := by
  unfold qEq qMul qAdd
  simp only [Int.natCast_mul, Int.add_mul, Int.mul_assoc]
  ac_rfl

theorem qAdd_neg_self (a : Q) : qSub a a ≈ qZero := by
  unfold qEq qSub qAdd qNeg qZero
  simp [Int.neg_mul, Int.add_right_neg]

theorem qSub_add_cancel (a b : Q) : qAdd (qSub a b) b ≈ a := by
  unfold qEq qSub qAdd qNeg
  simp only [Int.natCast_mul, Int.neg_mul, Int.add_mul, Int.mul_assoc]
  have h1 : -(b.num * ((a.den : Int) * ((b.den : Int) * (a.den : Int)))) +
            b.num * ((a.den : Int) * ((b.den : Int) * (a.den : Int))) = 0 :=
    Int.add_left_neg _
  rw [Int.add_assoc, h1, Int.add_zero]
  ac_rfl

theorem qAdd_sub_cancel (a b : Q) : qSub (qAdd a b) b ≈ a := by
  unfold qEq qSub qAdd qNeg
  simp only [Int.natCast_mul, Int.neg_mul, Int.add_mul, Int.mul_assoc]
  have h1 : b.num * ((a.den : Int) * ((b.den : Int) * (a.den : Int))) +
            -(b.num * ((a.den : Int) * ((b.den : Int) * (a.den : Int)))) = 0 :=
    Int.add_right_neg _
  rw [Int.add_assoc, h1, Int.add_zero]
  ac_rfl

-- Congruence and monotonicity lemmas
theorem qAdd_le_add {a b c d : Q} (h1 : a ≼ b) (h2 : c ≼ d) : qAdd a c ≼ qAdd b d := by
  unfold qLe qAdd at *
  simp only [Int.natCast_mul]
  have ha : (0 : Int) ≤ (a.den : Int) := by omega
  have hb : (0 : Int) ≤ (b.den : Int) := by omega
  have hc : (0 : Int) ≤ (c.den : Int) := by omega
  have hd : (0 : Int) ≤ (d.den : Int) := by omega
  have h1' : (a.num * (b.den : Int)) * ((c.den : Int) * (d.den : Int)) ≤
             (b.num * (a.den : Int)) * ((c.den : Int) * (d.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg hc hd)
  have h2' : (c.num * (d.den : Int)) * ((a.den : Int) * (b.den : Int)) ≤
             (d.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg ha hb)
  have e1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) =
            (a.num * (b.den : Int)) * ((c.den : Int) * (d.den : Int)) := by ac_rfl
  have e2 : b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) =
            (b.num * (a.den : Int)) * ((c.den : Int) * (d.den : Int)) := by ac_rfl
  have e3 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) =
            (c.num * (d.den : Int)) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  have e4 : d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) =
            (d.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  rw [Int.add_mul, Int.add_mul, e1, e2, e3, e4]
  exact Int.add_le_add h1' h2'

theorem qAdd_congr {a b c d : Q} (h1 : a ≈ b) (h2 : c ≈ d) : qAdd a c ≈ qAdd b d :=
  qLe_antisymm (qAdd_le_add (qLe_of_eq h1) (qLe_of_eq h2))
               (qAdd_le_add (qLe_of_eq (qEq_symm h1)) (qLe_of_eq (qEq_symm h2)))

theorem qNeg_le_neg {a b : Q} (h : a ≼ b) : qNeg b ≼ qNeg a := by
  unfold qLe qNeg at *; simp [Int.neg_mul]; omega

theorem qSub_le_sub {a b c d : Q} (h1 : a ≼ b) (h2 : d ≼ c) : qSub a c ≼ qSub b d :=
  qAdd_le_add h1 (qNeg_le_neg h2)

theorem qSub_congr {a b c d : Q} (h1 : a ≈ b) (h2 : c ≈ d) : qSub a c ≈ qSub b d :=
  qLe_antisymm (qSub_le_sub (qLe_of_eq h1) (qLe_of_eq (qEq_symm h2)))
               (qSub_le_sub (qLe_of_eq (qEq_symm h1)) (qLe_of_eq h2))

theorem qSub_nonneg_iff {a b : Q} : qZero ≼ qSub a b ↔ b ≼ a := by
  unfold qLe qSub qAdd qNeg qZero
  simp only [Int.zero_mul, Int.neg_mul]
  omega

theorem qSub_pos_iff {a b : Q} : qZero ≺ qSub a b ↔ b ≺ a := by
  unfold qLt qSub qAdd qNeg qZero
  simp only [Int.zero_mul, Int.neg_mul]
  omega

theorem qMul_le_mul_of_nonneg_left {a b c : Q} (hc : qZero ≼ c) (h : a ≼ b) :
    qMul c a ≼ qMul c b := by
  rw [qZero_le_iff] at hc
  unfold qLe qMul at *
  simp only [Int.natCast_mul]
  have hcd : (0 : Int) ≤ (c.den : Int) := by omega
  have h' : (a.num * (b.den : Int)) * (c.num * (c.den : Int)) ≤
            (b.num * (a.den : Int)) * (c.num * (c.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h (Int.mul_nonneg hc hcd)
  have e1 : c.num * a.num * ((c.den : Int) * (b.den : Int)) =
            (a.num * (b.den : Int)) * (c.num * (c.den : Int)) := by ac_rfl
  have e2 : c.num * b.num * ((c.den : Int) * (a.den : Int)) =
            (b.num * (a.den : Int)) * (c.num * (c.den : Int)) := by ac_rfl
  rw [e1, e2]; exact h'

theorem qMul_le_mul_of_nonneg_right {a b c : Q} (hc : qZero ≼ c) (h : a ≼ b) :
    qMul a c ≼ qMul b c :=
  qLe_trans (qLe_of_eq (qMul_comm a c))
    (qLe_trans (qMul_le_mul_of_nonneg_left hc h) (qLe_of_eq (qMul_comm c b)))

theorem qMul_congr {a b c d : Q} (h1 : a ≈ b) (h2 : c ≈ d) : qMul a c ≈ qMul b d := by
  unfold qEq qMul at *
  simp only [Int.natCast_mul]
  calc a.num * c.num * ((b.den : Int) * (d.den : Int))
      = (a.num * (b.den : Int)) * (c.num * (d.den : Int)) := by ac_rfl
    _ = (b.num * (a.den : Int)) * (d.num * (c.den : Int)) := by rw [h1, h2]
    _ = b.num * d.num * ((a.den : Int) * (c.den : Int)) := by ac_rfl

theorem qMul_nonneg {a b : Q} (ha : qZero ≼ a) (hb : qZero ≼ b) : qZero ≼ qMul a b := by
  rw [qZero_le_iff] at *; exact Int.mul_nonneg ha hb

theorem qMul_pos {a b : Q} (ha : qZero ≺ a) (hb : qZero ≺ b) : qZero ≺ qMul a b := by
  rw [qZero_lt_iff] at *; exact Int.mul_pos ha hb

theorem qPow_nonneg {a : Q} (ha : qZero ≼ a) : ∀ n, qZero ≼ qPow a n
  | 0 => by show qZero ≼ qOne; decide
  | n + 1 => qMul_nonneg ha (qPow_nonneg ha n)

theorem qPow_pos {a : Q} (ha : qZero ≺ a) : ∀ n, qZero ≺ qPow a n
  | 0 => by show qZero ≺ qOne; decide
  | n + 1 => qMul_pos ha (qPow_pos ha n)

theorem qLe_of_mul_le_mul_left {a b c : Q} (hc : qZero ≺ c) (h : qMul c a ≼ qMul c b) :
    a ≼ b := by
  rw [qZero_lt_iff] at hc
  unfold qLe qMul at *
  simp only [Int.natCast_mul] at h
  have hcd : (0 : Int) < (c.den : Int) := qDen_pos_int c
  have e1 : c.num * a.num * ((c.den : Int) * (b.den : Int)) =
            (a.num * (b.den : Int)) * (c.num * (c.den : Int)) := by ac_rfl
  have e2 : c.num * b.num * ((c.den : Int) * (a.den : Int)) =
            (b.num * (a.den : Int)) * (c.num * (c.den : Int)) := by ac_rfl
  rw [e1, e2] at h
  exact Int.le_of_mul_le_mul_right h (Int.mul_pos hc hcd)

theorem qLt_of_mul_lt_mul_left {a b c : Q} (hc : qZero ≺ c) (h : qMul c a ≺ qMul c b) :
    a ≺ b := by
  rw [qZero_lt_iff] at hc
  unfold qLt qMul at *
  simp only [Int.natCast_mul] at h
  have hcd : (0 : Int) < (c.den : Int) := qDen_pos_int c
  have e1 : c.num * a.num * ((c.den : Int) * (b.den : Int)) =
            (a.num * (b.den : Int)) * (c.num * (c.den : Int)) := by ac_rfl
  have e2 : c.num * b.num * ((c.den : Int) * (a.den : Int)) =
            (b.num * (a.den : Int)) * (c.num * (c.den : Int)) := by ac_rfl
  rw [e1, e2] at h
  exact Int.lt_of_mul_lt_mul_right h (Int.le_of_lt (Int.mul_pos hc hcd))

theorem qMul_lt_mul_of_pos_left {a b c : Q} (hc : qZero ≺ c) (h : a ≺ b) :
    qMul c a ≺ qMul c b := by
  rw [qZero_lt_iff] at hc
  unfold qLt qMul at *
  simp only [Int.natCast_mul]
  have hcd : (0 : Int) < (c.den : Int) := qDen_pos_int c
  have h' : (a.num * (b.den : Int)) * (c.num * (c.den : Int)) <
            (b.num * (a.den : Int)) * (c.num * (c.den : Int)) :=
    Int.mul_lt_mul_of_pos_right h (Int.mul_pos hc hcd)
  have e1 : c.num * a.num * ((c.den : Int) * (b.den : Int)) =
            (a.num * (b.den : Int)) * (c.num * (c.den : Int)) := by ac_rfl
  have e2 : c.num * b.num * ((c.den : Int) * (a.den : Int)) =
            (b.num * (a.den : Int)) * (c.num * (c.den : Int)) := by ac_rfl
  rw [e1, e2]; exact h'

theorem qAdd_le_iff_le_sub {a b c : Q} : qAdd a b ≼ c ↔ a ≼ qSub c b := by
  constructor
  · intro h
    exact qLe_trans (qLe_of_eq (qEq_symm (qAdd_sub_cancel a b))) (qSub_le_sub h (qLe_refl b))
  · intro h
    exact qLe_trans (qAdd_le_add h (qLe_refl b)) (qLe_of_eq (qSub_add_cancel c b))

theorem qLe_of_add_le_add_right {a b c : Q} (h : qAdd a c ≼ qAdd b c) : a ≼ b :=
  qLe_trans (qAdd_le_iff_le_sub.mp h) (qLe_of_eq (qAdd_sub_cancel b c))

theorem qOfNat_add (m n : Nat) : qOfNat (m + n) ≈ qAdd (qOfNat m) (qOfNat n) := by
  unfold qEq qOfNat qAdd; simp

theorem qOfNat_mul (m n : Nat) : qOfNat (m * n) ≈ qMul (qOfNat m) (qOfNat n) := by
  unfold qEq qOfNat qMul; simp [Int.natCast_mul]

theorem qOfNat_le {m n : Nat} (h : m ≤ n) : qOfNat m ≼ qOfNat n := by
  unfold qLe qOfNat; simp; omega

theorem qMin_le_left (a b : Q) : qMin a b ≼ a := by
  unfold qMin; split
  · exact qLe_refl a
  · rename_i h; exact qLe_of_lt (qNot_le_iff_lt.mp h)

theorem qMin_le_right (a b : Q) : qMin a b ≼ b := by
  unfold qMin; split
  · assumption
  · exact qLe_refl b

theorem qLe_min {a b c : Q} (h1 : c ≼ a) (h2 : c ≼ b) : c ≼ qMin a b := by
  unfold qMin; split
  · exact h1
  · exact h2

theorem qSub_sub_comm (a b c : Q) : qSub (qSub a b) c ≈ qSub (qSub a c) b := by
  unfold qEq qSub qAdd qNeg
  simp only [Int.natCast_mul, Int.neg_mul, Int.add_mul, Int.mul_assoc]
  have : ∀ (x y z : Int), (x + y) + z = (x + z) + y := fun x y z => by omega
  have e1 : a.num * ((b.den : Int) * ((c.den : Int) * ((a.den : Int) * ((c.den : Int) * (b.den : Int))))) =
            a.num * ((c.den : Int) * ((b.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))))) := by ac_rfl
  have e2 : b.num * ((a.den : Int) * ((c.den : Int) * ((a.den : Int) * ((c.den : Int) * (b.den : Int))))) =
            b.num * ((a.den : Int) * ((c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))))) := by ac_rfl
  have e3 : c.num * ((a.den : Int) * ((b.den : Int) * ((a.den : Int) * ((c.den : Int) * (b.den : Int))))) =
            c.num * ((a.den : Int) * ((b.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))))) := by ac_rfl
  rw [e1, e2, e3]; exact this _ _ _

theorem qAdd_sub_assoc (a b c : Q) : qAdd a (qSub b c) ≈ qSub (qAdd a b) c := by
  unfold qEq qSub qAdd qNeg
  simp only [Int.natCast_mul, Int.neg_mul, Int.add_mul, Int.mul_assoc]
  have h : ∀ (x y z : Int), x + (y + z) = (x + y) + z := fun x y z => by omega
  have e2 : b.num * ((c.den : Int) * ((a.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))))) =
            b.num * ((a.den : Int) * ((c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))))) := by ac_rfl
  have e3 : c.num * ((b.den : Int) * ((a.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))))) =
            c.num * ((a.den : Int) * ((b.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))))) := by ac_rfl
  rw [e2, e3]; exact h _ _ _

theorem qMul_sub (a b c : Q) : qMul a (qSub b c) ≈ qSub (qMul a b) (qMul a c) := by
  unfold qEq qSub qAdd qNeg qMul
  simp only [Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.mul_add, Int.add_mul, Int.mul_assoc]
  have e1 : a.num * (b.num * ((c.den : Int) * ((a.den : Int) * ((b.den : Int) * ((a.den : Int) * (c.den : Int)))))) =
            a.num * (b.num * ((a.den : Int) * ((c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int)))))) := by ac_rfl
  have e2 : a.num * (c.num * ((b.den : Int) * ((a.den : Int) * ((b.den : Int) * ((a.den : Int) * (c.den : Int)))))) =
            a.num * (c.num * ((a.den : Int) * ((b.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int)))))) := by ac_rfl
  rw [e1, e2]

theorem qSub_mul (a b c : Q) : qMul (qSub a b) c ≈ qSub (qMul a c) (qMul b c) := by
  exact qEq_trans (qMul_comm _ _)
    (qEq_trans (qMul_sub c a b) (qSub_congr (qMul_comm c a) (qMul_comm c b)))

-- ============================================================================
-- Section 2: Binomial Distributed Storage Model & First-Principles Equivalence
-- ============================================================================

def qSum : List Q → Q
  | [] => qZero
  | x :: xs => qAdd x (qSum xs)

theorem qSum_append (xs ys : List Q) : qSum (xs ++ ys) ≈ qAdd (qSum xs) (qSum ys) := by
  induction xs with
  | nil => exact qEq_symm (qZero_add _)
  | cons x xs ih =>
    show qAdd x (qSum (xs ++ ys)) ≈ qAdd (qAdd x (qSum xs)) (qSum ys)
    exact qEq_trans (qAdd_congr (qEq_refl x) ih) (qEq_symm (qAdd_assoc x _ _))

theorem qSum_nonneg {xs : List Q} (h : ∀ x ∈ xs, qZero ≼ x) : qZero ≼ qSum xs := by
  induction xs with
  | nil => exact qLe_refl qZero
  | cons x xs ih =>
    have hx := h x (List.Mem.head _)
    have hxs := ih (fun y hy => h y (List.Mem.tail _ hy))
    exact qLe_trans (qLe_of_eq (qEq_symm (qAdd_zero qZero))) (qAdd_le_add hx hxs)

/-- Exact recovery probability Pr_p(∑_{i ∈ R} x_i ≥ thr) where each node i is
    accessed independently with probability p. -/
def probGe (p : Q) (thr : Q) : List Q → Q
  | [] => if thr ≼ qZero then qOne else qZero
  | x :: xs =>
      qAdd (qMul p (probGe p (qSub thr x) xs))
           (qMul (qSub qOne p) (probGe p thr xs))

/-- Explicit enumeration of all 2^n access masks R ⊆ {0, ..., n-1}. -/
def allMasks : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
      let prev := allMasks n
      prev.map (fun m => true :: m) ++ prev.map (fun m => false :: m)

def maskProb (p : Q) : List Bool → Q
  | [] => qOne
  | true  :: bs => qMul p (maskProb p bs)
  | false :: bs => qMul (qSub qOne p) (maskProb p bs)

def maskedSum : List Bool → List Q → Q
  | [], _ => qZero
  | _, [] => qZero
  | true  :: bs, x :: xs => qAdd x (maskedSum bs xs)
  | false :: bs, _ :: xs => maskedSum bs xs

def subsetSumProb (p : Q) (thr : Q) (xs : List Q) : Q :=
  qSum ((allMasks xs.length).map (fun m =>
    if thr ≼ maskedSum m xs then maskProb p m else qZero))

theorem qSum_map_mul (c : Q) (ls : List Q) :
    qSum (ls.map (qMul c)) ≈ qMul c (qSum ls) := by
  induction ls with
  | nil => exact qEq_symm (qMul_zero c)
  | cons a as ih =>
    show qAdd (qMul c a) (qSum (as.map (qMul c))) ≈ qMul c (qAdd a (qSum as))
    exact qEq_trans (qAdd_congr (qEq_refl _) ih) (qEq_symm (qMul_add c a (qSum as)))

theorem qSum_map_congr {α : Type} (f g : α → Q) (ls : List α)
    (h : ∀ a ∈ ls, f a ≈ g a) : qSum (ls.map f) ≈ qSum (ls.map g) := by
  induction ls with
  | nil => exact qEq_refl qZero
  | cons a as ih =>
    exact qAdd_congr (h a (List.Mem.head _)) (ih (fun b hb => h b (List.Mem.tail _ hb)))

/-- First-principles equivalence: `probGe p thr xs` equals the explicit sum over all
    2^n subsets R ⊆ {0, ..., n-1} of p^|R| (1-p)^(n-|R|) · 1[∑_{i ∈ R} x_i ≥ thr]. -/
theorem probGe_eq_subsetSum (p thr : Q) (xs : List Q) :
    probGe p thr xs ≈ subsetSumProb p thr xs := by
  induction xs generalizing thr with
  | nil =>
    unfold probGe subsetSumProb allMasks maskedSum maskProb qSum
    simp only [List.length_nil, List.map_cons, List.map_nil]
    split <;> exact qEq_symm (qAdd_zero _)
  | cons x xs ih =>
    unfold probGe subsetSumProb allMasks
    simp only [List.length_cons, List.map_append, List.map_map]
    refine qEq_trans ?_ (qEq_symm (qSum_append _ _))
    apply qAdd_congr
    · -- true branch: thr ≼ x + maskedSum m xs ↔ thr - x ≼ maskedSum m xs
      refine qEq_trans (qMul_congr (qEq_refl p) (ih (qSub thr x))) ?_
      unfold subsetSumProb
      refine qEq_trans (qEq_symm (qSum_map_mul p _)) ?_
      simp only [List.map_map]
      apply qSum_map_congr
      intro m _
      simp only [Function.comp, maskedSum, maskProb]
      have hiff : thr ≼ qAdd x (maskedSum m xs) ↔ qSub thr x ≼ maskedSum m xs := by
        constructor
        · intro h
          exact qLe_trans (qSub_le_sub h (qLe_refl x))
            (qLe_of_eq (qEq_trans (qSub_congr (qAdd_comm x _) (qEq_refl x)) (qAdd_sub_cancel _ x)))
        · intro h
          exact qLe_trans (qLe_of_eq (qEq_symm (qSub_add_cancel thr x)))
            (qLe_trans (qAdd_le_add h (qLe_refl x)) (qLe_of_eq (qAdd_comm _ x)))
      by_cases h1 : qSub thr x ≼ maskedSum m xs
      · have h2 : thr ≼ qAdd x (maskedSum m xs) := hiff.mpr h1
        simp [h1, h2, qEq_refl]
      · have h2 : ¬(thr ≼ qAdd x (maskedSum m xs)) := fun hc => h1 (hiff.mp hc)
        simp [h1, h2]
        exact qMul_zero p
    · -- false branch
      refine qEq_trans (qMul_congr (qEq_refl (qSub qOne p)) (ih thr)) ?_
      unfold subsetSumProb
      refine qEq_trans (qEq_symm (qSum_map_mul (qSub qOne p) _)) ?_
      simp only [List.map_map]
      apply qSum_map_congr
      intro m _
      simp only [Function.comp, maskedSum, maskProb]
      by_cases h1 : thr ≼ maskedSum m xs
      · simp [h1, qEq_refl]
      · simp [h1]; exact qMul_zero _

-- Basic properties of probGe
theorem probGe_congr_thr {p t1 t2 : Q} (ht : t1 ≈ t2) (xs : List Q) :
    probGe p t1 xs ≈ probGe p t2 xs := by
  induction xs generalizing t1 t2 with
  | nil =>
    unfold probGe
    have hiff : t1 ≼ qZero ↔ t2 ≼ qZero :=
      ⟨fun h => qLe_trans (qLe_of_eq (qEq_symm ht)) h,
       fun h => qLe_trans (qLe_of_eq ht) h⟩
    by_cases h1 : t1 ≼ qZero
    · simp [h1, hiff.mp h1, qEq_refl]
    · simp [h1, show ¬(t2 ≼ qZero) from fun hc => h1 (hiff.mpr hc), qEq_refl]
  | cons x xs ih =>
    unfold probGe
    exact qAdd_congr
      (qMul_congr (qEq_refl p) (ih (qSub_congr ht (qEq_refl x))))
      (qMul_congr (qEq_refl _) (ih ht))

theorem probGe_nonneg {p : Q} (hp0 : qZero ≼ p) (hp1 : p ≼ qOne) (thr : Q) (xs : List Q) :
    qZero ≼ probGe p thr xs := by
  have hq0 : qZero ≼ qSub qOne p := qSub_nonneg_iff.mpr hp1
  induction xs generalizing thr with
  | nil =>
    unfold probGe; split
    · decide
    · exact qLe_refl qZero
  | cons x xs ih =>
    unfold probGe
    exact qLe_trans (qLe_of_eq (qEq_symm (qAdd_zero qZero)))
      (qAdd_le_add (qMul_nonneg hp0 (ih (qSub thr x))) (qMul_nonneg hq0 (ih thr)))

theorem probGe_le_one {p : Q} (hp0 : qZero ≼ p) (hp1 : p ≼ qOne) (thr : Q) (xs : List Q) :
    probGe p thr xs ≼ qOne := by
  have hq0 : qZero ≼ qSub qOne p := qSub_nonneg_iff.mpr hp1
  induction xs generalizing thr with
  | nil =>
    unfold probGe; split
    · exact qLe_refl qOne
    · decide
  | cons x xs ih =>
    unfold probGe
    have h1 := qMul_le_mul_of_nonneg_left hp0 (ih (qSub thr x))
    have h2 := qMul_le_mul_of_nonneg_left hq0 (ih thr)
    refine qLe_trans (qAdd_le_add h1 h2) ?_
    refine qLe_of_eq (qEq_trans (qAdd_congr (qMul_one p) (qMul_one (qSub qOne p))) ?_)
    exact qEq_trans (qAdd_comm p (qSub qOne p)) (qSub_add_cancel qOne p)

theorem probGe_of_le_zero {p : Q}
    {thr : Q} (ht : thr ≼ qZero) (xs : List Q) (hx : ∀ x ∈ xs, qZero ≼ x) :
    probGe p thr xs ≈ qOne := by
  induction xs generalizing thr with
  | nil =>
    unfold probGe; simp [ht, qEq_refl]
  | cons x xs ih =>
    unfold probGe
    have hx0 := hx x (List.Mem.head _)
    have hxs : ∀ y ∈ xs, qZero ≼ y := fun y hy => hx y (List.Mem.tail _ hy)
    have htx : qSub thr x ≼ qZero :=
      qLe_trans (qSub_le_sub ht hx0) (qLe_of_eq (qAdd_neg_self qZero))
    have h1 := ih htx hxs
    have h2 := ih ht hxs
    refine qEq_trans (qAdd_congr (qMul_congr (qEq_refl p) h1) (qMul_congr (qEq_refl _) h2)) ?_
    exact qEq_trans (qAdd_congr (qMul_one p) (qMul_one (qSub qOne p)))
      (qEq_trans (qAdd_comm p (qSub qOne p)) (qSub_add_cancel qOne p))

theorem probGe_mono_thr {p : Q} (hp0 : qZero ≼ p) (hp1 : p ≼ qOne)
    {t1 t2 : Q} (ht : t1 ≼ t2) (xs : List Q) :
    probGe p t2 xs ≼ probGe p t1 xs := by
  have hq0 : qZero ≼ qSub qOne p := qSub_nonneg_iff.mpr hp1
  induction xs generalizing t1 t2 with
  | nil =>
    unfold probGe
    by_cases h2 : t2 ≼ qZero
    · have h1 : t1 ≼ qZero := qLe_trans ht h2
      simp [h1, h2, qLe_refl]
    · simp [h2]
      split
      · decide
      · exact qLe_refl qZero
  | cons x xs ih =>
    unfold probGe
    exact qAdd_le_add
      (qMul_le_mul_of_nonneg_left hp0 (ih (qSub_le_sub ht (qLe_refl x))))
      (qMul_le_mul_of_nonneg_left hq0 (ih ht))

-- Permutation invariance via adjacent swaps
theorem probGe_swap (p thr x y : Q) (xs : List Q) :
    probGe p thr (x :: y :: xs) ≈ probGe p thr (y :: x :: xs) := by
  unfold probGe
  let q := qSub qOne p
  have hxy := probGe_congr_thr (p := p) (qSub_sub_comm thr x y) xs
  have lhs : qAdd (qMul p (qAdd (qMul p (probGe p (qSub (qSub thr x) y) xs))
                                (qMul q (probGe p (qSub thr x) xs))))
                  (qMul q (qAdd (qMul p (probGe p (qSub thr y) xs))
                                (qMul q (probGe p thr xs)))) ≈
             qAdd (qAdd (qMul (qMul p p) (probGe p (qSub (qSub thr x) y) xs))
                        (qMul (qMul p q) (probGe p (qSub thr x) xs)))
                  (qAdd (qMul (qMul q p) (probGe p (qSub thr y) xs))
                        (qMul (qMul q q) (probGe p thr xs))) :=
    qAdd_congr
      (qEq_trans (qMul_add _ _ _) (qAdd_congr (qEq_symm (qMul_assoc _ _ _)) (qEq_symm (qMul_assoc _ _ _))))
      (qEq_trans (qMul_add _ _ _) (qAdd_congr (qEq_symm (qMul_assoc _ _ _)) (qEq_symm (qMul_assoc _ _ _))))
  have rhs : qAdd (qMul p (qAdd (qMul p (probGe p (qSub (qSub thr y) x) xs))
                                (qMul q (probGe p (qSub thr y) xs))))
                  (qMul q (qAdd (qMul p (probGe p (qSub thr x) xs))
                                (qMul q (probGe p thr xs)))) ≈
             qAdd (qAdd (qMul (qMul p p) (probGe p (qSub (qSub thr y) x) xs))
                        (qMul (qMul p q) (probGe p (qSub thr y) xs)))
                  (qAdd (qMul (qMul q p) (probGe p (qSub thr x) xs))
                        (qMul (qMul q q) (probGe p thr xs))) :=
    qAdd_congr
      (qEq_trans (qMul_add _ _ _) (qAdd_congr (qEq_symm (qMul_assoc _ _ _)) (qEq_symm (qMul_assoc _ _ _))))
      (qEq_trans (qMul_add _ _ _) (qAdd_congr (qEq_symm (qMul_assoc _ _ _)) (qEq_symm (qMul_assoc _ _ _))))
  refine qEq_trans lhs (qEq_trans ?_ (qEq_symm rhs))
  let A1 := qMul (qMul p p) (probGe p (qSub (qSub thr x) y) xs)
  let A2 := qMul (qMul p p) (probGe p (qSub (qSub thr y) x) xs)
  let B1 := qMul (qMul p q) (probGe p (qSub thr x) xs)
  let B2 := qMul (qMul q p) (probGe p (qSub thr x) xs)
  let C1 := qMul (qMul q p) (probGe p (qSub thr y) xs)
  let C2 := qMul (qMul p q) (probGe p (qSub thr y) xs)
  let D  := qMul (qMul q q) (probGe p thr xs)
  have hA : A1 ≈ A2 := qMul_congr (qEq_refl _) hxy
  have hB : B1 ≈ B2 := qMul_congr (qMul_comm p q) (qEq_refl _)
  have hC : C1 ≈ C2 := qMul_congr (qMul_comm q p) (qEq_refl _)
  have hmid : qAdd (qAdd A1 B1) (qAdd C1 D) ≈ qAdd (qAdd A1 C1) (qAdd B1 D) := by
    refine qEq_trans (qAdd_assoc A1 B1 (qAdd C1 D)) ?_
    refine qEq_trans (qAdd_congr (qEq_refl A1)
      (qEq_trans (qEq_symm (qAdd_assoc B1 C1 D))
        (qEq_trans (qAdd_congr (qAdd_comm B1 C1) (qEq_refl D))
          (qAdd_assoc C1 B1 D)))) ?_
    exact qEq_symm (qAdd_assoc A1 C1 (qAdd B1 D))
  exact qEq_trans hmid (qAdd_congr (qAdd_congr hA hC) (qAdd_congr hB (qEq_refl D)))

-- Insertion sort in descending order
def insertDesc (x : Q) : List Q → List Q
  | [] => [x]
  | y :: ys => if y ≼ x then x :: y :: ys else y :: insertDesc x ys

def sortDesc : List Q → List Q
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

def isDesc : List Q → Prop
  | [] => True
  | [_] => True
  | x :: y :: xs => y ≼ x ∧ isDesc (y :: xs)

theorem insertDesc_length (x : Q) (xs : List Q) : (insertDesc x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    unfold insertDesc; split
    · rfl
    · simp [ih]

theorem sortDesc_length (xs : List Q) : (sortDesc xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sortDesc, insertDesc_length, ih]

theorem insertDesc_sum (x : Q) (xs : List Q) : qSum (insertDesc x xs) ≈ qAdd x (qSum xs) := by
  induction xs with
  | nil => exact qEq_refl _
  | cons y ys ih =>
    unfold insertDesc; split
    · exact qEq_refl _
    · show qAdd y (qSum (insertDesc x ys)) ≈ qAdd x (qAdd y (qSum ys))
      refine qEq_trans (qAdd_congr (qEq_refl y) ih) ?_
      exact qEq_trans (qEq_symm (qAdd_assoc y x _))
        (qEq_trans (qAdd_congr (qAdd_comm y x) (qEq_refl _)) (qAdd_assoc x y _))

theorem sortDesc_sum (xs : List Q) : qSum (sortDesc xs) ≈ qSum xs := by
  induction xs with
  | nil => exact qEq_refl _
  | cons x xs ih =>
    exact qEq_trans (insertDesc_sum x (sortDesc xs)) (qAdd_congr (qEq_refl x) ih)

theorem insertDesc_probGe (p thr x : Q) (xs : List Q) :
    probGe p thr (insertDesc x xs) ≈ probGe p thr (x :: xs) := by
  induction xs generalizing thr with
  | nil => exact qEq_refl _
  | cons y ys ih =>
    unfold insertDesc; split
    · exact qEq_refl _
    · refine qEq_trans ?_ (probGe_swap p thr y x ys)
      unfold probGe
      exact qAdd_congr (qMul_congr (qEq_refl p) (ih (qSub thr y)))
                       (qMul_congr (qEq_refl _) (ih thr))

theorem sortDesc_probGe (p thr : Q) (xs : List Q) :
    probGe p thr (sortDesc xs) ≈ probGe p thr xs := by
  induction xs generalizing thr with
  | nil => exact qEq_refl _
  | cons x xs ih =>
    refine qEq_trans (insertDesc_probGe p thr x (sortDesc xs)) ?_
    unfold probGe
    exact qAdd_congr (qMul_congr (qEq_refl p) (ih (qSub thr x)))
                     (qMul_congr (qEq_refl _) (ih thr))

theorem insertDesc_mem {x y : Q} {xs : List Q} :
    y ∈ insertDesc x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [insertDesc]
  | cons z zs ih =>
    unfold insertDesc; split
    · simp
    · simp only [List.mem_cons, ih]
      exact ⟨fun h => by cases h with | inl h1 => exact Or.inr (Or.inl h1) | inr h2 => cases h2 with | inl h3 => exact Or.inl h3 | inr h4 => exact Or.inr (Or.inr h4),
             fun h => by cases h with | inl h1 => exact Or.inr (Or.inl h1) | inr h2 => cases h2 with | inl h3 => exact Or.inl h3 | inr h4 => exact Or.inr (Or.inr h4)⟩

theorem sortDesc_mem {y : Q} {xs : List Q} : y ∈ sortDesc xs ↔ y ∈ xs := by
  induction xs with
  | nil => simp [sortDesc]
  | cons x xs ih => simp only [sortDesc, insertDesc_mem, List.mem_cons, ih]

theorem insertDesc_isDesc (x : Q) {xs : List Q} (h : isDesc xs) : isDesc (insertDesc x xs) := by
  induction xs with
  | nil => trivial
  | cons y ys ih =>
    unfold insertDesc; split
    · rename_i hle; exact ⟨hle, h⟩
    · rename_i hnot
      have hxy : x ≼ y := qLe_of_lt (qNot_le_iff_lt.mp hnot)
      cases ys with
      | nil => exact ⟨hxy, trivial⟩
      | cons z zs =>
        have ⟨hzy, hdesc⟩ := h
        have ih' := ih hdesc
        unfold insertDesc at ih' ⊢
        by_cases hzx : z ≼ x
        · simp only [hzx, ↓reduceIte] at ih' ⊢
          exact ⟨hxy, ih'⟩
        · simp only [hzx, ↓reduceIte] at ih' ⊢
          exact ⟨hzy, ih'⟩

theorem sortDesc_isDesc (xs : List Q) : isDesc (sortDesc xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact insertDesc_isDesc x ih

theorem isDesc_head_ge {x : Q} {xs : List Q} (h : isDesc (x :: xs)) :
    ∀ y ∈ xs, y ≼ x := by
  induction xs generalizing x with
  | nil => intro y hy; cases hy
  | cons z zs ih =>
    intro y hy
    have ⟨hzx, hdesc⟩ := h
    cases hy with
    | head => exact hzx
    | tail _ hmem => exact qLe_trans (ih hdesc y hmem) hzx

theorem isDesc_append_ge {A B : List Q} (h : isDesc (A ++ B)) :
    ∀ a ∈ A, ∀ b ∈ B, b ≼ a := by
  induction A with
  | nil => intro a ha; cases ha
  | cons x xs ih =>
    intro a ha b hb
    cases ha with
    | head =>
      exact isDesc_head_ge h b (List.mem_append_right xs hb)
    | tail _ hmem =>
      have hdesc : isDesc (xs ++ B) := by
        cases hxs : xs ++ B with
        | nil => trivial
        | cons z zs =>
          have h' : isDesc (x :: z :: zs) := by rw [← hxs]; exact h
          exact h'.2
      exact ih hdesc a hmem b hb

-- Capping all weights at 1
def capOne (xs : List Q) : List Q := xs.map (qMin qOne)

theorem capOne_length (xs : List Q) : (capOne xs).length = xs.length :=
  List.length_map _

theorem capOne_sum_le (xs : List Q) : qSum (capOne xs) ≼ qSum xs := by
  induction xs with
  | nil => exact qLe_refl qZero
  | cons x xs ih => exact qAdd_le_add (qMin_le_right qOne x) ih

theorem capOne_nonneg {xs : List Q} (h : ∀ x ∈ xs, qZero ≼ x) :
    ∀ x ∈ capOne xs, qZero ≼ x := by
  intro y hy
  unfold capOne at hy
  rw [List.mem_map] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact qLe_min (by decide) (h x hx)

theorem capOne_le_one (xs : List Q) : ∀ x ∈ capOne xs, x ≼ qOne := by
  intro y hy
  unfold capOne at hy
  rw [List.mem_map] at hy
  obtain ⟨x, _, rfl⟩ := hy
  exact qMin_le_left qOne x

theorem capOne_probGe {p : Q}
    {thr : Q} (ht : thr ≼ qOne) (xs : List Q) (hx : ∀ x ∈ xs, qZero ≼ x) :
    probGe p thr (capOne xs) ≈ probGe p thr xs := by
  induction xs generalizing thr with
  | nil => exact qEq_refl _
  | cons x xs ih =>
    have hx0 := hx x (List.Mem.head _)
    have hxs : ∀ y ∈ xs, qZero ≼ y := fun y hy => hx y (List.Mem.tail _ hy)
    have hcap_nn := capOne_nonneg hxs
    unfold capOne
    simp only [List.map_cons, probGe]
    apply qAdd_congr
    · apply qMul_congr (qEq_refl p)
      unfold qMin
      split
      · rename_i h1x
        have ht1 : qSub thr qOne ≼ qZero := qLe_trans (qSub_le_sub ht (qLe_refl qOne)) (qLe_of_eq (qAdd_neg_self qOne))
        have htx : qSub thr x ≼ qZero := qLe_trans (qSub_le_sub ht h1x) (qLe_of_eq (qAdd_neg_self qOne))
        exact qEq_trans (probGe_of_le_zero ht1 (capOne xs) hcap_nn)
                        (qEq_symm (probGe_of_le_zero htx xs hxs))
      · have htx_le : qSub thr x ≼ qOne :=
          qLe_trans (qSub_le_sub ht hx0) (qLe_of_eq (qEq_trans (qAdd_congr (qEq_refl qOne) (by unfold qEq qNeg qZero; simp)) (qAdd_zero qOne)))
        exact ih htx_le hxs
    · exact qMul_congr (qEq_refl _) (ih ht hxs)

-- Minimal spreading attainment
def minimalSpreading (T n : Nat) : List Q :=
  List.replicate T qOne ++ List.replicate (n - T) qZero

theorem probGe_replicate_zero (p thr : Q) (m : Nat) :
    probGe p thr (List.replicate m qZero) ≈ if thr ≼ qZero then qOne else qZero := by
  induction m with
  | zero => exact qEq_refl _
  | succ m ih =>
    simp only [List.replicate_succ, probGe]
    have h0 : qSub thr qZero ≈ thr := by
      unfold qEq qSub qAdd qNeg qZero; simp
    have h1 := qEq_trans (probGe_congr_thr h0 _) ih
    refine qEq_trans (qAdd_congr (qMul_congr (qEq_refl p) h1) (qMul_congr (qEq_refl _) ih)) ?_
    let R := if thr ≼ qZero then qOne else qZero
    refine qEq_trans (qEq_symm (qAdd_mul p (qSub qOne p) R)) ?_
    exact qEq_trans (qMul_congr (qEq_trans (qAdd_comm p _) (qSub_add_cancel qOne p)) (qEq_refl R)) (qOne_mul R)

theorem probGe_replicate_one_append (p : Q) (T : Nat) (m : Nat) :
    probGe p qOne (List.replicate T qOne ++ List.replicate m qZero) ≈
      qSub qOne (qPow (qSub qOne p) T) := by
  induction T with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, qPow]
    refine qEq_trans (probGe_replicate_zero p qOne m) ?_
    have h10 : ¬(qOne ≼ qZero) := by decide
    simp [h10]
    exact qEq_symm (qAdd_neg_self qOne)
  | succ T ih =>
    simp only [List.replicate_succ, List.cons_append, probGe, qPow]
    have hnn : ∀ x ∈ (List.replicate T qOne ++ List.replicate m qZero), qZero ≼ x := by
      intro x hx
      rw [List.mem_append] at hx
      cases hx with
      | inl h => rw [List.mem_replicate] at h; rw [h.2]; decide
      | inr h => rw [List.mem_replicate] at h; rw [h.2]; exact qLe_refl qZero
    have h1 := probGe_of_le_zero (p := p) (qLe_of_eq (qAdd_neg_self qOne)) _ hnn
    refine qEq_trans (qAdd_congr (qMul_congr (qEq_refl p) h1) (qMul_congr (qEq_refl _) ih)) ?_
    let q := qSub qOne p
    let qt := qPow q T
    refine qEq_trans (qAdd_congr (qMul_one p) (qEq_trans (qMul_sub q qOne qt) (qSub_congr (qMul_one q) (qEq_refl _)))) ?_
    refine qEq_trans (qAdd_sub_assoc p q (qMul q qt)) ?_
    exact qSub_congr (qEq_trans (qAdd_comm p q) (qSub_add_cancel qOne p)) (qEq_refl _)

theorem qSum_replicate_zero (m : Nat) : qSum (List.replicate m qZero) ≈ qZero := by
  induction m with
  | zero => exact qEq_refl _
  | succ m ih => exact qEq_trans (qAdd_congr (qEq_refl qZero) ih) (qZero_add qZero)

theorem qSum_replicate_one (T : Nat) : qSum (List.replicate T qOne) ≈ qOfNat T := by
  induction T with
  | zero => exact qEq_refl _
  | succ T ih =>
    simp only [List.replicate_succ, qSum]
    refine qEq_trans (qAdd_congr (qEq_refl qOne) ih) ?_
    exact qEq_trans (qAdd_comm qOne (qOfNat T)) (qEq_symm (qOfNat_add T 1))

/-- Theorem (Attainment): Minimal spreading on n ≥ T nodes has total budget T and
    exact recovery probability 1 - (1 - p)^T. -/
theorem minimal_spreading_attains (p : Q) (T n : Nat) (hTn : T ≤ n) :
    (minimalSpreading T n).length = n ∧
    qSum (minimalSpreading T n) ≈ qOfNat T ∧
    probGe p qOne (minimalSpreading T n) ≈ qSub qOne (qPow (qSub qOne p) T) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold minimalSpreading; simp; omega
  · unfold minimalSpreading
    exact qEq_trans (qSum_append _ _)
      (qEq_trans (qAdd_congr (qSum_replicate_one T) (qSum_replicate_zero (n - T))) (qAdd_zero _))
  · exact probGe_replicate_one_append p T (n - T)

-- ============================================================================
-- Section 3: Markov, Second-Order Peeling, and Main Optimality Theorems
-- ============================================================================

theorem qSub_one_sub (p : Q) : qSub qOne (qSub qOne p) ≈ p := by
  unfold qEq qSub qAdd qNeg qOne
  simp only [Int.natCast_mul, Int.neg_mul, Int.add_mul, Int.mul_assoc, Int.one_mul,
             Int.neg_add, Int.neg_neg]
  have h1 : ((1 : Nat) : Int) = 1 := rfl
  rw [h1]
  simp only [Int.one_mul]
  have h0 : (p.den : Int) * (p.den : Int) + -((p.den : Int) * (p.den : Int)) = 0 :=
    Int.add_right_neg _
  rw [← Int.add_assoc, h0, Int.zero_add]

theorem probGe_eq_zero_of_sum_lt {p : Q} {thr : Q} (xs : List Q)
    (hx : ∀ x ∈ xs, qZero ≼ x) (hsum : qSum xs ≺ thr) :
    probGe p thr xs ≈ qZero := by
  induction xs generalizing thr with
  | nil =>
    unfold probGe
    have hnot : ¬(thr ≼ qZero) := qNot_le_iff_lt.mpr hsum
    simp [hnot, qEq_refl]
  | cons x xs ih =>
    have hxs : ∀ y ∈ xs, qZero ≼ y := fun y hy => hx y (List.Mem.tail _ hy)
    have hx0 := hx x (List.Mem.head _)
    have h1 : qSum xs ≺ qSub thr x := by
      have hpos : qZero ≺ qSub thr (qAdd x (qSum xs)) := qSub_pos_iff.mpr hsum
      have hsum_eq : qSub (qSub thr x) (qSum xs) ≈ qSub thr (qAdd x (qSum xs)) := by
        unfold qEq qSub qAdd qNeg
        simp only [Int.natCast_mul, Int.neg_mul, Int.add_mul, Int.mul_assoc]
        have hneg : ∀ (a b c : Int), a + -b + -c = a + -(b + c) := fun a b c => by omega
        have e2 : x.num * ((thr.den : Int) * (((qSum xs).den : Int) * ((thr.den : Int) * ((x.den : Int) * ((qSum xs).den : Int))))) =
                  x.num * (((qSum xs).den : Int) * ((thr.den : Int) * ((thr.den : Int) * ((x.den : Int) * ((qSum xs).den : Int))))) := by ac_rfl
        have e3 : (qSum xs).num * ((thr.den : Int) * ((x.den : Int) * ((thr.den : Int) * ((x.den : Int) * ((qSum xs).den : Int))))) =
                  (qSum xs).num * ((x.den : Int) * ((thr.den : Int) * ((thr.den : Int) * ((x.den : Int) * ((qSum xs).den : Int))))) := by ac_rfl
        rw [e2, e3, ← hneg]
      exact qSub_pos_iff.mp (qLt_of_lt_of_le hpos (qLe_of_eq (qEq_symm hsum_eq)))
    have h2 : qSum xs ≺ thr :=
      qLt_of_le_of_lt (qLe_trans (qLe_of_eq (qEq_symm (qZero_add _))) (qAdd_le_add hx0 (qLe_refl _))) hsum
    unfold probGe
    exact qEq_trans (qAdd_congr (qEq_trans (qMul_congr (qEq_refl p) (ih hxs h1)) (qMul_zero p))
                                (qEq_trans (qMul_congr (qEq_refl _) (ih hxs h2)) (qMul_zero _)))
                    (qAdd_zero qZero)

/-- First-principles Markov inequality for `probGe`:
    thr * Pr_p(∑ x_i ξ_i ≥ thr) ≤ p * ∑ x_i. -/
theorem probGe_markov {p : Q} (hp0 : qZero ≼ p) (hp1 : p ≼ qOne)
    {thr : Q} (ht : qZero ≺ thr) (xs : List Q) (hx : ∀ x ∈ xs, qZero ≼ x) :
    qMul thr (probGe p thr xs) ≼ qMul p (qSum xs) := by
  have hq0 : qZero ≼ qSub qOne p := qSub_nonneg_iff.mpr hp1
  induction xs generalizing thr with
  | nil =>
    unfold probGe qSum
    have hnot : ¬(thr ≼ qZero) := qNot_le_iff_lt.mpr ht
    simp only [hnot, ↓reduceIte]
    exact qLe_of_eq (qEq_trans (qMul_zero thr) (qEq_symm (qMul_zero p)))
  | cons x xs ih =>
    have hx0 := hx x (List.Mem.head _)
    have hxs : ∀ y ∈ xs, qZero ≼ y := fun y hy => hx y (List.Mem.tail _ hy)
    unfold probGe qSum
    -- thr * (p * P1 + q * P2) = p * (thr * P1) + q * (thr * P2)
    have hexp : qMul thr (qAdd (qMul p (probGe p (qSub thr x) xs))
                               (qMul (qSub qOne p) (probGe p thr xs))) ≈
                qAdd (qMul p (qMul thr (probGe p (qSub thr x) xs)))
                     (qMul (qSub qOne p) (qMul thr (probGe p thr xs))) := by
      refine qEq_trans (qMul_add thr _ _) (qAdd_congr ?_ ?_)
      · exact qEq_trans (qEq_symm (qMul_assoc thr p _))
          (qEq_trans (qMul_congr (qMul_comm thr p) (qEq_refl _)) (qMul_assoc p thr _))
      · exact qEq_trans (qEq_symm (qMul_assoc thr (qSub qOne p) _))
          (qEq_trans (qMul_congr (qMul_comm thr (qSub qOne p)) (qEq_refl _)) (qMul_assoc (qSub qOne p) thr _))
    refine qLe_trans (qLe_of_eq hexp) ?_
    have h2 : qMul thr (probGe p thr xs) ≼ qMul p (qSum xs) := ih ht hxs
    have h1 : qMul thr (probGe p (qSub thr x) xs) ≼ qAdd x (qMul p (qSum xs)) := by
      by_cases htx : thr ≼ x
      · have hle1 : qMul thr (probGe p (qSub thr x) xs) ≼ x :=
          qLe_trans (qMul_le_mul_of_nonneg_left (qLe_of_lt ht) (probGe_le_one hp0 hp1 _ _))
            (qLe_trans (qLe_of_eq (qMul_one thr)) htx)
        exact qLe_trans hle1
          (qLe_trans (qLe_of_eq (qEq_symm (qAdd_zero x)))
            (qAdd_le_add (qLe_refl x) (qMul_nonneg hp0 (qSum_nonneg hxs))))
      · have hpos : qZero ≺ qSub thr x := qSub_pos_iff.mpr (qNot_le_iff_lt.mp htx)
        have hsplit : qMul thr (probGe p (qSub thr x) xs) ≈
                      qAdd (qMul x (probGe p (qSub thr x) xs))
                           (qMul (qSub thr x) (probGe p (qSub thr x) xs)) := by
          refine qEq_trans (qMul_congr (qEq_symm (qEq_trans (qAdd_comm x _) (qSub_add_cancel thr x))) (qEq_refl _)) ?_
          exact qAdd_mul x (qSub thr x) _
        refine qLe_trans (qLe_of_eq hsplit) (qAdd_le_add ?_ (ih hpos hxs))
        exact qLe_trans (qMul_le_mul_of_nonneg_left hx0 (probGe_le_one hp0 hp1 _ _)) (qLe_of_eq (qMul_one x))
    have hcomb := qAdd_le_add (qMul_le_mul_of_nonneg_left hp0 h1) (qMul_le_mul_of_nonneg_left hq0 h2)
    refine qLe_trans hcomb (qLe_of_eq ?_)
    -- p * (x + p * S) + (1 - p) * (p * S) = p * x + (p + (1 - p)) * (p * S) = p * (x + S)
    let pS := qMul p (qSum xs)
    refine qEq_trans (qAdd_congr (qMul_add p x pS) (qEq_refl _)) ?_
    refine qEq_trans (qAdd_assoc (qMul p x) (qMul p pS) (qMul (qSub qOne p) pS)) ?_
    refine qEq_trans (qAdd_congr (qEq_refl (qMul p x))
      (qEq_trans (qEq_symm (qAdd_mul p (qSub qOne p) pS))
        (qEq_trans (qMul_congr (qEq_trans (qAdd_comm p _) (qSub_add_cancel qOne p)) (qEq_refl pS))
                   (qOne_mul pS)))) ?_
    exact qEq_symm (qMul_add p x (qSum xs))

/-- Theorem 1: For T = 1, all n ≥ 1, all p ∈ [0, 1], and all nonnegative allocations
    with ∑ x_i ≤ 1, minimal spreading is globally optimal: Pr_p(∑ x_i ξ_i ≥ 1) ≤ p = 1 - (1 - p)^1. -/
theorem minimal_spreading_optimal_T1 {p : Q} (hp0 : qZero ≼ p) (hp1 : p ≼ qOne)
    (xs : List Q) (hx : ∀ x ∈ xs, qZero ≼ x) (hsum : qSum xs ≼ qOne) :
    probGe p qOne xs ≼ qSub qOne (qPow (qSub qOne p) 1) := by
  have hm := probGe_markov hp0 hp1 (by show qZero ≺ qOne; decide) xs hx
  have h1 : probGe p qOne xs ≼ p :=
    qLe_trans (qLe_of_eq (qEq_symm (qOne_mul _)))
      (qLe_trans hm (qLe_trans (qMul_le_mul_of_nonneg_left hp0 hsum) (qLe_of_eq (qMul_one p))))
  have hpow : qSub qOne (qPow (qSub qOne p) 1) ≈ p := by
    unfold qPow
    exact qEq_trans (qSub_congr (qEq_refl qOne) (qMul_one (qSub qOne p))) (qSub_one_sub p)
  exact qLe_trans h1 (qLe_of_eq (qEq_symm hpow))

-- Leave-one-out sum for the second-order peeling inequality
def looSum (p thr : Q) (pre : List Q) : List Q → Q
  | [] => qZero
  | x :: xs =>
      qAdd (qMul x (probGe p (qSub thr x) (pre ++ xs)))
           (looSum p thr (pre ++ [x]) xs)

theorem probGe_perm_append_cons (p thr a : Q) (pre rest : List Q) :
    probGe p thr (pre ++ a :: rest) ≈ probGe p thr (a :: (pre ++ rest)) := by
  induction pre generalizing thr with
  | nil => exact qEq_refl _
  | cons b pre ih =>
    simp only [List.cons_append]
    refine qEq_trans ?_ (probGe_swap p thr b a (pre ++ rest))
    unfold probGe
    exact qAdd_congr (qMul_congr (qEq_refl p) (ih (qSub thr b)))
                     (qMul_congr (qEq_refl _) (ih thr))

theorem looSum_step (p thr a : Q) (pre ys : List Q) :
    qAdd (qMul p (looSum p (qSub thr a) pre ys))
         (qMul (qSub qOne p) (looSum p thr pre ys)) ≈
    looSum p thr (a :: pre) ys := by
  induction ys generalizing pre with
  | nil =>
    unfold looSum
    exact qEq_trans (qAdd_congr (qMul_zero p) (qMul_zero _)) (qAdd_zero qZero)
  | cons y ys ih =>
    unfold looSum
    let q := qSub qOne p
    let A1 := qMul y (probGe p (qSub (qSub thr a) y) (pre ++ ys))
    let B1 := looSum p (qSub thr a) (pre ++ [y]) ys
    let A2 := qMul y (probGe p (qSub thr y) (pre ++ ys))
    let B2 := looSum p thr (pre ++ [y]) ys
    -- p*(A1+B1) + q*(A2+B2) = (p*A1 + q*A2) + (p*B1 + q*B2)
    have hrearr : qAdd (qMul p (qAdd A1 B1)) (qMul q (qAdd A2 B2)) ≈
                  qAdd (qAdd (qMul p A1) (qMul q A2)) (qAdd (qMul p B1) (qMul q B2)) := by
      refine qEq_trans (qAdd_congr (qMul_add p A1 B1) (qMul_add q A2 B2)) ?_
      refine qEq_trans (qAdd_assoc (qMul p A1) (qMul p B1) _) ?_
      refine qEq_trans (qAdd_congr (qEq_refl _)
        (qEq_trans (qEq_symm (qAdd_assoc (qMul p B1) (qMul q A2) (qMul q B2)))
          (qEq_trans (qAdd_congr (qAdd_comm (qMul p B1) (qMul q A2)) (qEq_refl _))
            (qAdd_assoc (qMul q A2) (qMul p B1) (qMul q B2))))) ?_
      exact qEq_symm (qAdd_assoc (qMul p A1) (qMul q A2) _)
    refine qEq_trans hrearr (qAdd_congr ?_ (ih (pre ++ [y])))
    -- p * (y * P(thr-a-y)) + q * (y * P(thr-y)) = y * (p * P((thr-y)-a) + q * P(thr-y))
    have hswap := probGe_congr_thr (p := p) (qSub_sub_comm thr a y) (pre ++ ys)
    have h1 : qMul p A1 ≈ qMul y (qMul p (probGe p (qSub (qSub thr y) a) (pre ++ ys))) :=
      qEq_trans (qEq_symm (qMul_assoc p y _))
        (qEq_trans (qMul_congr (qMul_comm p y) hswap) (qMul_assoc y p _))
    have h2 : qMul q A2 ≈ qMul y (qMul q (probGe p (qSub thr y) (pre ++ ys))) :=
      qEq_trans (qEq_symm (qMul_assoc q y _))
        (qEq_trans (qMul_congr (qMul_comm q y) (qEq_refl _)) (qMul_assoc y q _))
    exact qEq_trans (qAdd_congr h1 h2) (qEq_symm (qMul_add y _ _))

theorem looSum_nonneg {p : Q} (hp0 : qZero ≼ p) (hp1 : p ≼ qOne)
    (thr : Q) (pre ys : List Q) (hy : ∀ y ∈ ys, qZero ≼ y) :
    qZero ≼ looSum p thr pre ys := by
  induction ys generalizing pre with
  | nil => exact qLe_refl qZero
  | cons y ys ih =>
    unfold looSum
    have hy0 := hy y (List.Mem.head _)
    have hys : ∀ z ∈ ys, qZero ≼ z := fun z hz => hy z (List.Mem.tail _ hz)
    exact qLe_trans (qLe_of_eq (qEq_symm (qAdd_zero qZero)))
      (qAdd_le_add (qMul_nonneg hy0 (probGe_nonneg hp0 hp1 _ _)) (ih (pre ++ [y]) hys))

/-- Peeling Lemma: thr * Pr_p(∑ x_i ξ_i ≥ thr) ≤ p * ∑_j x_j * Pr_p(∑_{k ≠ j} x_k ξ_k ≥ thr - x_j). -/
theorem probGe_peel {p : Q} (hp0 : qZero ≼ p) (hp1 : p ≼ qOne)
    {thr : Q} (ht : qZero ≺ thr) (xs : List Q) (hx : ∀ x ∈ xs, qZero ≼ x) :
    qMul thr (probGe p thr xs) ≼ qMul p (looSum p thr [] xs) := by
  have hq0 : qZero ≼ qSub qOne p := qSub_nonneg_iff.mpr hp1
  induction xs generalizing thr with
  | nil =>
    unfold probGe looSum
    have hnot : ¬(thr ≼ qZero) := qNot_le_iff_lt.mpr ht
    simp only [hnot, ↓reduceIte]
    exact qLe_of_eq (qEq_trans (qMul_zero thr) (qEq_symm (qMul_zero p)))
  | cons x xs ih =>
    have hx0 := hx x (List.Mem.head _)
    have hxs : ∀ y ∈ xs, qZero ≼ y := fun y hy => hx y (List.Mem.tail _ hy)
    unfold probGe
    have hexp : qMul thr (qAdd (qMul p (probGe p (qSub thr x) xs))
                               (qMul (qSub qOne p) (probGe p thr xs))) ≈
                qAdd (qMul p (qMul thr (probGe p (qSub thr x) xs)))
                     (qMul (qSub qOne p) (qMul thr (probGe p thr xs))) := by
      refine qEq_trans (qMul_add thr _ _) (qAdd_congr ?_ ?_)
      · exact qEq_trans (qEq_symm (qMul_assoc thr p _))
          (qEq_trans (qMul_congr (qMul_comm thr p) (qEq_refl _)) (qMul_assoc p thr _))
      · exact qEq_trans (qEq_symm (qMul_assoc thr (qSub qOne p) _))
          (qEq_trans (qMul_congr (qMul_comm thr (qSub qOne p)) (qEq_refl _)) (qMul_assoc (qSub qOne p) thr _))
    refine qLe_trans (qLe_of_eq hexp) ?_
    have h2 : qMul thr (probGe p thr xs) ≼ qMul p (looSum p thr [] xs) := ih ht hxs
    have h1 : qMul thr (probGe p (qSub thr x) xs) ≼
              qAdd (qMul x (probGe p (qSub thr x) xs)) (qMul p (looSum p (qSub thr x) [] xs)) := by
      by_cases htx : thr ≼ x
      · have hle : qMul thr (probGe p (qSub thr x) xs) ≼ qMul x (probGe p (qSub thr x) xs) :=
          qMul_le_mul_of_nonneg_right (probGe_nonneg hp0 hp1 _ _) htx
        exact qLe_trans hle
          (qLe_trans (qLe_of_eq (qEq_symm (qAdd_zero _)))
            (qAdd_le_add (qLe_refl _) (qMul_nonneg hp0 (looSum_nonneg hp0 hp1 _ _ _ hxs))))
      · have hpos : qZero ≺ qSub thr x := qSub_pos_iff.mpr (qNot_le_iff_lt.mp htx)
        have hsplit : qMul thr (probGe p (qSub thr x) xs) ≈
                      qAdd (qMul x (probGe p (qSub thr x) xs))
                           (qMul (qSub thr x) (probGe p (qSub thr x) xs)) :=
          qEq_trans (qMul_congr (qEq_symm (qEq_trans (qAdd_comm x _) (qSub_add_cancel thr x))) (qEq_refl _))
                    (qAdd_mul x (qSub thr x) _)
        exact qLe_trans (qLe_of_eq hsplit) (qAdd_le_add (qLe_refl _) (ih hpos hxs))
    have hcomb := qAdd_le_add (qMul_le_mul_of_nonneg_left hp0 h1) (qMul_le_mul_of_nonneg_left hq0 h2)
    refine qLe_trans hcomb (qLe_of_eq ?_)
    -- p * (x * P + p * L1) + q * (p * L2) = p * (x * P + (p * L1 + q * L2)) = p * looSum p thr [] (x :: xs)
    let xP := qMul x (probGe p (qSub thr x) xs)
    let L1 := looSum p (qSub thr x) [] xs
    let L2 := looSum p thr [] xs
    let q := qSub qOne p
    have hqL2 : qMul q (qMul p L2) ≈ qMul p (qMul q L2) :=
      qEq_trans (qEq_symm (qMul_assoc q p L2))
        (qEq_trans (qMul_congr (qMul_comm q p) (qEq_refl L2)) (qMul_assoc p q L2))
    refine qEq_trans (qAdd_congr (qMul_add p xP (qMul p L1)) hqL2) ?_
    refine qEq_trans (qAdd_assoc (qMul p xP) (qMul p (qMul p L1)) (qMul p (qMul q L2))) ?_
    refine qEq_trans (qAdd_congr (qEq_refl _) (qEq_symm (qMul_add p (qMul p L1) (qMul q L2)))) ?_
    refine qEq_trans (qEq_symm (qMul_add p xP (qAdd (qMul p L1) (qMul q L2)))) ?_
    apply qMul_congr (qEq_refl p)
    unfold looSum
    exact qAdd_congr (qEq_refl xP) (looSum_step p thr x [] xs)

theorem looSum_markov_bound {p : Q} (hp0 : qZero ≼ p) (hp1 : p ≼ qOne)
    {thr δ : Q} (hδ : qZero ≺ δ) (pre ys : List Q)
    (hpre : ∀ z ∈ pre, qZero ≼ z)
    (hy0 : ∀ y ∈ ys, qZero ≼ y)
    (hyδ : ∀ y ∈ ys, δ ≼ qSub thr y) :
    qMul δ (looSum p thr pre ys) ≼ qMul p (qMul (qSum ys) (qSum (pre ++ ys))) := by
  induction ys generalizing pre with
  | nil =>
    unfold looSum qSum
    exact qLe_of_eq (qEq_trans (qMul_zero δ)
      (qEq_symm (qEq_trans (qMul_congr (qEq_refl p) (qZero_mul _)) (qMul_zero p))))
  | cons y ys ih =>
    have hy_nn := hy0 y (List.Mem.head _)
    have hys_nn : ∀ z ∈ ys, qZero ≼ z := fun z hz => hy0 z (List.Mem.tail _ hz)
    have hy_d := hyδ y (List.Mem.head _)
    have hys_d : ∀ z ∈ ys, δ ≼ qSub thr z := fun z hz => hyδ z (List.Mem.tail _ hz)
    have hpre_y : ∀ z ∈ (pre ++ [y]), qZero ≼ z := by
      intro z hz; rw [List.mem_append] at hz
      cases hz with
      | inl h => exact hpre z h
      | inr h => simp at h; rw [h]; exact hy_nn
    have hpre_ys : ∀ z ∈ (pre ++ ys), qZero ≼ z := by
      intro z hz; rw [List.mem_append] at hz
      cases hz with
      | inl h => exact hpre z h
      | inr h => exact hys_nn z h
    have hsum_eq : qSum ((pre ++ [y]) ++ ys) ≈ qSum (pre ++ (y :: ys)) := by
      rw [List.append_assoc]; exact qEq_refl _
    have hsum_le : qSum (pre ++ ys) ≼ qSum (pre ++ (y :: ys)) := by
      refine qLe_trans (qLe_of_eq (qSum_append pre ys)) ?_
      refine qLe_trans ?_ (qLe_of_eq (qEq_symm (qSum_append pre (y :: ys))))
      apply qAdd_le_add (qLe_refl _)
      show qSum ys ≼ qAdd y (qSum ys)
      exact qLe_trans (qLe_of_eq (qEq_symm (qZero_add (qSum ys)))) (qAdd_le_add hy_nn (qLe_refl (qSum ys)))
    unfold looSum
    refine qLe_trans (qLe_of_eq (qMul_add δ _ _)) ?_
    have hterm1 : qMul δ (qMul y (probGe p (qSub thr y) (pre ++ ys))) ≼
                  qMul p (qMul y (qSum (pre ++ (y :: ys)))) := by
      have hm := probGe_markov hp0 hp1 (qLt_of_lt_of_le hδ hy_d) (pre ++ ys) hpre_ys
      have hm' : qMul δ (probGe p (qSub thr y) (pre ++ ys)) ≼ qMul p (qSum (pre ++ ys)) :=
        qLe_trans (qMul_le_mul_of_nonneg_right (probGe_nonneg hp0 hp1 _ _) hy_d) hm
      have h1 : qMul δ (qMul y (probGe p (qSub thr y) (pre ++ ys))) ≈
                qMul y (qMul δ (probGe p (qSub thr y) (pre ++ ys))) :=
        qEq_trans (qEq_symm (qMul_assoc δ y _))
          (qEq_trans (qMul_congr (qMul_comm δ y) (qEq_refl _)) (qMul_assoc y δ _))
      refine qLe_trans (qLe_of_eq h1) ?_
      refine qLe_trans (qMul_le_mul_of_nonneg_left hy_nn hm') ?_
      refine qLe_trans (qMul_le_mul_of_nonneg_left hy_nn (qMul_le_mul_of_nonneg_left hp0 hsum_le)) ?_
      exact qLe_of_eq (qEq_trans (qEq_symm (qMul_assoc y p _))
        (qEq_trans (qMul_congr (qMul_comm y p) (qEq_refl _)) (qMul_assoc p y _)))
    have hterm2 : qMul δ (looSum p thr (pre ++ [y]) ys) ≼
                  qMul p (qMul (qSum ys) (qSum (pre ++ (y :: ys)))) :=
      qLe_trans (ih (pre ++ [y]) hpre_y hys_nn hys_d)
        (qLe_of_eq (qMul_congr (qEq_refl p) (qMul_congr (qEq_refl _) hsum_eq)))
    refine qLe_trans (qAdd_le_add hterm1 hterm2) (qLe_of_eq ?_)
    refine qEq_trans (qEq_symm (qMul_add p _ _)) ?_
    exact qMul_congr (qEq_refl p) (qEq_symm (qAdd_mul y (qSum ys) _))

/-- Second-Order Peeling Markov Inequality:
    If every x_i ∈ xs satisfies 0 ≤ x_i and δ ≤ thr - x_i (with δ > 0, thr > 0), then
    thr * δ * Pr_p(∑ x_i ξ_i ≥ thr) ≤ p^2 * (∑ x_i)^2. -/
theorem probGe_second_order {p : Q} (hp0 : qZero ≼ p) (hp1 : p ≼ qOne)
    {thr δ : Q} (ht : qZero ≺ thr) (hδ : qZero ≺ δ)
    (xs : List Q) (hx0 : ∀ x ∈ xs, qZero ≼ x) (hxδ : ∀ x ∈ xs, δ ≼ qSub thr x) :
    qMul (qMul thr δ) (probGe p thr xs) ≼ qMul (qMul p p) (qMul (qSum xs) (qSum xs)) := by
  have hpeel := probGe_peel hp0 hp1 ht xs hx0
  have hloo := looSum_markov_bound hp0 hp1 hδ [] xs (fun _ h => by cases h) hx0 hxδ
  have h1 : qMul (qMul thr δ) (probGe p thr xs) ≈ qMul δ (qMul thr (probGe p thr xs)) :=
    qEq_trans (qMul_congr (qMul_comm thr δ) (qEq_refl _)) (qMul_assoc δ thr _)
  refine qLe_trans (qLe_of_eq h1) ?_
  refine qLe_trans (qMul_le_mul_of_nonneg_left (qLe_of_lt hδ) hpeel) ?_
  have h2 : qMul δ (qMul p (looSum p thr [] xs)) ≈ qMul p (qMul δ (looSum p thr [] xs)) :=
    qEq_trans (qEq_symm (qMul_assoc δ p _))
      (qEq_trans (qMul_congr (qMul_comm δ p) (qEq_refl _)) (qMul_assoc p δ _))
  refine qLe_trans (qLe_of_eq h2) ?_
  refine qLe_trans (qMul_le_mul_of_nonneg_left hp0 hloo) ?_
  exact qLe_of_eq (qEq_symm (qMul_assoc p p _))

-- Exact decomposition by A (length T) and B
theorem probGe_append_le {p : Q} (hp0 : qZero ≼ p) (hp1 : p ≼ qOne)
    (thr : Q) (A B : List Q) :
    probGe p thr (A ++ B) ≼
      qAdd (qSub qOne (qPow (qSub qOne p) A.length))
           (qMul (qPow (qSub qOne p) A.length) (probGe p thr B)) := by
  have hq0 : qZero ≼ qSub qOne p := qSub_nonneg_iff.mpr hp1
  induction A with
  | nil =>
    simp only [List.nil_append, List.length_nil, qPow]
    exact qLe_of_eq (qEq_symm (qEq_trans (qAdd_congr (qAdd_neg_self qOne) (qOne_mul _)) (qZero_add _)))
  | cons a A ih =>
    simp only [List.cons_append, List.length_cons, probGe, qPow]
    let q := qSub qOne p
    let qt := qPow q A.length
    have h1 : qMul p (probGe p (qSub thr a) (A ++ B)) ≼ p :=
      qLe_trans (qMul_le_mul_of_nonneg_left hp0 (probGe_le_one hp0 hp1 _ _)) (qLe_of_eq (qMul_one p))
    have h2 := qMul_le_mul_of_nonneg_left hq0 ih
    refine qLe_trans (qAdd_le_add h1 h2) (qLe_of_eq ?_)
    -- p + q * ((1 - qt) + qt * PB) = (1 - q*qt) + (q*qt)*PB
    refine qEq_trans (qAdd_congr (qEq_refl p) (qMul_add q (qSub qOne qt) (qMul qt (probGe p thr B)))) ?_
    refine qEq_trans (qEq_symm (qAdd_assoc p (qMul q (qSub qOne qt)) (qMul q (qMul qt (probGe p thr B))))) ?_
    apply qAdd_congr
    · refine qEq_trans (qAdd_congr (qEq_refl p) (qEq_trans (qMul_sub q qOne qt) (qSub_congr (qMul_one q) (qEq_refl _)))) ?_
      refine qEq_trans (qAdd_sub_assoc p q (qMul q qt)) ?_
      exact qSub_congr (qEq_trans (qAdd_comm p q) (qSub_add_cancel qOne p)) (qEq_refl _)
    · exact qEq_symm (qMul_assoc q qt _)

def failSum (p : Q) (B : List Q) : List Q → Q
  | [] => qZero
  | a :: as => qAdd (qSub qOne (probGe p (qSub qOne a) B)) (failSum p B as)

theorem probGe_decomp {p : Q} (hp0 : qZero ≼ p) (hp1 : p ≼ qOne)
    (A B : List Q) (hA : 0 < A.length) :
    qAdd (probGe p qOne (A ++ B))
         (qMul p (qMul (qPow (qSub qOne p) (A.length - 1)) (failSum p B A))) ≼
    qAdd (qSub qOne (qPow (qSub qOne p) A.length))
         (qMul (qPow (qSub qOne p) A.length) (probGe p qOne B)) := by
  have hq0 : qZero ≼ qSub qOne p := qSub_nonneg_iff.mpr hp1
  induction A with
  | nil => simp at hA
  | cons a A ih =>
    cases A with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.length_singleton, Nat.sub_self,
                 probGe, failSum, qPow]
      let q := qSub qOne p
      let Pa := probGe p (qSub qOne a) B
      let PB := probGe p qOne B
      -- (p*Pa + q*PB) + p*(1*((1 - Pa) + 0)) = (1 - q) + q*PB
      apply qLe_of_eq
      have hfail : qMul p (qMul qOne (qAdd (qSub qOne Pa) qZero)) ≈ qSub p (qMul p Pa) := by
        refine qEq_trans (qMul_congr (qEq_refl p) (qEq_trans (qOne_mul _) (qAdd_zero _))) ?_
        exact qEq_trans (qMul_sub p qOne Pa) (qSub_congr (qMul_one p) (qEq_refl _))
      have hrhs : qAdd (qSub qOne (qMul q qOne)) (qMul (qMul q qOne) PB) ≈
                  qAdd p (qMul q PB) := by
        apply qAdd_congr
        · exact qEq_trans (qSub_congr (qEq_refl qOne) (qMul_one q)) (qSub_one_sub p)
        · exact qMul_congr (qMul_one q) (qEq_refl PB)
      refine qEq_trans (qAdd_congr (qEq_refl _) hfail) (qEq_trans ?_ (qEq_symm hrhs))
      -- (p*Pa + q*PB) + (p - p*Pa) = p + q*PB
      refine qEq_trans (qAdd_congr (qAdd_comm (qMul p Pa) (qMul q PB)) (qEq_refl _)) ?_
      refine qEq_trans (qAdd_assoc (qMul q PB) (qMul p Pa) (qSub p (qMul p Pa))) ?_
      refine qEq_trans (qAdd_congr (qEq_refl _) (qEq_trans (qAdd_comm _ _) (qSub_add_cancel p (qMul p Pa)))) ?_
      exact qAdd_comm (qMul q PB) p
    | cons a' A' =>
      let rest := a' :: A'
      have hrest : 0 < rest.length := by simp [rest]
      have ih' := ih hrest
      -- Note: (a :: rest).length - 1 = rest.length, and rest.length = (rest.length - 1) + 1
      have hlen : rest.length = (rest.length - 1) + 1 := by simp [rest]
      let q := qSub qOne p
      let t := rest.length
      let qt := qPow q t
      let Pa := probGe p (qSub qOne a) B
      let PB := probGe p qOne B
      have hstep1 : probGe p qOne (a :: rest ++ B) ≼
                    qAdd (qMul p (qAdd (qSub qOne qt) (qMul qt Pa)))
                         (qMul q (probGe p qOne (rest ++ B))) := by
        unfold probGe
        exact qAdd_le_add (qMul_le_mul_of_nonneg_left hp0 (probGe_append_le hp0 hp1 (qSub qOne a) rest B))
                          (qLe_refl _)
      have hstep2 : qAdd (qMul q (probGe p qOne (rest ++ B)))
                         (qMul q (qMul p (qMul (qPow q (t - 1)) (failSum p B rest)))) ≼
                    qAdd (qMul q (qSub qOne qt))
                         (qMul q (qMul qt PB)) := by
        refine qLe_trans (qLe_of_eq (qEq_symm (qMul_add q _ _))) ?_
        exact qLe_trans (qMul_le_mul_of_nonneg_left hq0 ih') (qLe_of_eq (qMul_add q _ _))
      -- Rewrite q * (p * (q^(t-1) * F)) ≈ p * (qt * F)
      have hqqt : qMul q (qPow q (t - 1)) ≈ qt := by
        show qMul q (qPow q (rest.length - 1)) ≈ qPow q rest.length
        rw [hlen]; exact qEq_refl _
      have htermF : qMul p (qMul qt (failSum p B (a :: rest))) ≈
                    qAdd (qMul p (qMul qt (qSub qOne Pa)))
                         (qMul q (qMul p (qMul (qPow q (t - 1)) (failSum p B rest)))) := by
        unfold failSum
        refine qEq_trans (qMul_congr (qEq_refl p) (qMul_add qt _ _)) ?_
        refine qEq_trans (qMul_add p _ _) (qAdd_congr (qEq_refl _) ?_)
        refine qEq_trans (qMul_congr (qEq_refl p) (qMul_congr (qEq_symm hqqt) (qEq_refl _))) ?_
        refine qEq_trans (qMul_congr (qEq_refl p) (qMul_assoc q (qPow q (t - 1)) _)) ?_
        exact qEq_trans (qEq_symm (qMul_assoc p q _))
          (qEq_trans (qMul_congr (qMul_comm p q) (qEq_refl _)) (qMul_assoc q p _))
      -- Combine hstep1 and htermF
      have hsub : (a :: rest).length - 1 = t := by simp [t]
      show qAdd (probGe p qOne (a :: rest ++ B))
                (qMul p (qMul (qPow q ((a :: rest).length - 1)) (failSum p B (a :: rest)))) ≼
           qAdd (qSub qOne (qPow q (a :: rest).length))
                (qMul (qPow q (a :: rest).length) PB)
      rw [hsub]
      refine qLe_trans (qAdd_le_add hstep1 (qLe_of_eq htermF)) ?_
      -- Rearrange: (X1 + Y1) + (X2 + Y2) = (X1 + X2) + (Y1 + Y2)
      let X1 := qMul p (qAdd (qSub qOne qt) (qMul qt Pa))
      let Y1 := qMul q (probGe p qOne (rest ++ B))
      let X2 := qMul p (qMul qt (qSub qOne Pa))
      let Y2 := qMul q (qMul p (qMul (qPow q (t - 1)) (failSum p B rest)))
      have hrearr : qAdd (qAdd X1 Y1) (qAdd X2 Y2) ≈ qAdd (qAdd X1 X2) (qAdd Y1 Y2) := by
        refine qEq_trans (qAdd_assoc X1 Y1 _) ?_
        refine qEq_trans (qAdd_congr (qEq_refl X1)
          (qEq_trans (qEq_symm (qAdd_assoc Y1 X2 Y2))
            (qEq_trans (qAdd_congr (qAdd_comm Y1 X2) (qEq_refl Y2))
              (qAdd_assoc X2 Y1 Y2)))) ?_
        exact qEq_symm (qAdd_assoc X1 X2 _)
      refine qLe_trans (qLe_of_eq hrearr) ?_
      -- X1 + X2 ≈ p!
      have hX : qAdd X1 X2 ≈ p := by
        refine qEq_trans (qEq_symm (qMul_add p _ _)) ?_
        refine qEq_trans (qMul_congr (qEq_refl p) ?_) (qMul_one p)
        refine qEq_trans (qAdd_assoc (qSub qOne qt) (qMul qt Pa) (qMul qt (qSub qOne Pa))) ?_
        refine qEq_trans (qAdd_congr (qEq_refl _) (qEq_trans (qEq_symm (qMul_add qt Pa (qSub qOne Pa)))
          (qEq_trans (qMul_congr (qEq_refl qt) (qEq_trans (qAdd_comm Pa _) (qSub_add_cancel qOne Pa)))
                     (qMul_one qt)))) ?_
        exact qSub_add_cancel qOne qt
      refine qLe_trans (qAdd_le_add (qLe_of_eq hX) hstep2) (qLe_of_eq ?_)
      -- p + (q * (1 - qt) + q * (qt * PB)) = (1 - q*qt) + (q*qt) * PB
      refine qEq_trans (qEq_symm (qAdd_assoc p (qMul q (qSub qOne qt)) (qMul q (qMul qt PB)))) ?_
      apply qAdd_congr
      · refine qEq_trans (qAdd_congr (qEq_refl p) (qEq_trans (qMul_sub q qOne qt) (qSub_congr (qMul_one q) (qEq_refl _)))) ?_
        refine qEq_trans (qAdd_sub_assoc p q (qMul q qt)) ?_
        exact qSub_congr (qEq_trans (qAdd_comm p q) (qSub_add_cancel qOne p)) (qEq_refl _)
      · exact qEq_symm (qMul_assoc q qt PB)

-- Counting & Markov lower bound on failSum
def heavyCount (thr : Q) (c : Q) : List Q → Nat
  | [] => 0
  | a :: as => (if thr ≼ qMul c (qSub qOne a) then 1 else 0) + heavyCount thr c as

def sumOneMinus : List Q → Q
  | [] => qZero
  | a :: as => qAdd (qSub qOne a) (sumOneMinus as)

theorem sumOneMinus_add_qSum (A : List Q) :
    qAdd (sumOneMinus A) (qSum A) ≈ qOfNat A.length := by
  induction A with
  | nil => exact qAdd_zero qZero
  | cons a A ih =>
    simp only [sumOneMinus, qSum, List.length_cons]
    -- ((1 - a) + S1) + (a + S2) = ((1 - a) + a) + (S1 + S2) = 1 + |A| = |A| + 1
    have hrearr : qAdd (qAdd (qSub qOne a) (sumOneMinus A)) (qAdd a (qSum A)) ≈
                  qAdd (qAdd (qSub qOne a) a) (qAdd (sumOneMinus A) (qSum A)) := by
      refine qEq_trans (qAdd_assoc (qSub qOne a) (sumOneMinus A) _) ?_
      refine qEq_trans (qAdd_congr (qEq_refl _)
        (qEq_trans (qEq_symm (qAdd_assoc (sumOneMinus A) a (qSum A)))
          (qEq_trans (qAdd_congr (qAdd_comm (sumOneMinus A) a) (qEq_refl _))
            (qAdd_assoc a (sumOneMinus A) (qSum A))))) ?_
      exact qEq_symm (qAdd_assoc (qSub qOne a) a _)
    exact qEq_trans hrearr
      (qEq_trans (qAdd_congr (qSub_add_cancel qOne a) ih)
        (qEq_trans (qAdd_comm qOne (qOfNat A.length)) (qEq_symm (qOfNat_add A.length 1))))

theorem sumOneMinus_le_mul_max (yMax : Q) (A : List Q)
    (hmax : ∀ a ∈ A, qSub qOne a ≼ yMax) :
    sumOneMinus A ≼ qMul (qOfNat A.length) yMax := by
  induction A with
  | nil =>
    unfold sumOneMinus; simp only [List.length_nil]
    exact qLe_of_eq (qEq_symm (qZero_mul yMax))
  | cons a A ih =>
    simp only [sumOneMinus, List.length_cons]
    have h1 := hmax a (List.Mem.head _)
    have h2 := ih (fun x hx => hmax x (List.Mem.tail _ hx))
    refine qLe_trans (qAdd_le_add h1 h2) (qLe_of_eq ?_)
    refine qEq_trans (qAdd_congr (qEq_symm (qOne_mul yMax)) (qEq_refl _)) ?_
    refine qEq_trans (qEq_symm (qAdd_mul qOne (qOfNat A.length) yMax)) ?_
    exact qMul_congr (qEq_trans (qAdd_comm qOne _) (qEq_symm (qOfNat_add A.length 1))) (qEq_refl yMax)

theorem counting_bound (thr c yMax : Q) (hthr : qZero ≼ thr) (hc : qZero ≼ c) (A : List Q)
    (hmax : ∀ a ∈ A, qSub qOne a ≼ yMax) :
    qMul c (sumOneMinus A) ≼
      qAdd (qMul (qOfNat A.length) thr)
           (qMul c (qMul (qOfNat (heavyCount thr c A)) yMax)) := by
  induction A with
  | nil =>
    unfold sumOneMinus heavyCount; simp only [List.length_nil]
    apply qLe_of_eq
    have h1 : qMul c qZero ≈ qZero := qMul_zero c
    have h2 : qMul (qOfNat 0) thr ≈ qZero := qZero_mul thr
    have h3 : qMul c (qMul (qOfNat 0) yMax) ≈ qZero :=
      qEq_trans (qMul_congr (qEq_refl c) (qZero_mul yMax)) (qMul_zero c)
    exact qEq_trans h1 (qEq_symm (qEq_trans (qAdd_congr h2 h3) (qAdd_zero qZero)))
  | cons a A ih =>
    have ha := hmax a (List.Mem.head _)
    have hA := ih (fun x hx => hmax x (List.Mem.tail _ hx))
    simp only [sumOneMinus, heavyCount, List.length_cons]
    refine qLe_trans (qLe_of_eq (qMul_add c (qSub qOne a) (sumOneMinus A))) ?_
    have hlen_thr : qAdd thr (qMul (qOfNat A.length) thr) ≈ qMul (qOfNat (A.length + 1)) thr := by
      refine qEq_trans (qAdd_congr (qEq_symm (qOne_mul thr)) (qEq_refl _)) ?_
      refine qEq_trans (qEq_symm (qAdd_mul qOne (qOfNat A.length) thr)) ?_
      exact qMul_congr (qEq_trans (qAdd_comm qOne _) (qEq_symm (qOfNat_add A.length 1))) (qEq_refl thr)
    by_cases hcond : thr ≼ qMul c (qSub qOne a)
    · simp only [hcond, ↓reduceIte]
      have hterm : qMul c (qSub qOne a) ≼ qMul c yMax := qMul_le_mul_of_nonneg_left hc ha
      have hcomb := qAdd_le_add hterm hA
      refine qLe_trans hcomb ?_
      -- c*yMax + (|A|*thr + c*(k*yMax)) ≤ (|A|+1)*thr + c*((1+k)*yMax)
      have h1 : qMul (qOfNat A.length) thr ≼ qMul (qOfNat (A.length + 1)) thr :=
        qLe_trans (qLe_of_eq (qEq_symm (qZero_add _)))
          (qLe_trans (qAdd_le_add hthr (qLe_refl _)) (qLe_of_eq hlen_thr))
      have h2 : qAdd (qMul c yMax) (qMul c (qMul (qOfNat (heavyCount thr c A)) yMax)) ≈
                qMul c (qMul (qOfNat (1 + heavyCount thr c A)) yMax) := by
        refine qEq_trans (qEq_symm (qMul_add c yMax _)) ?_
        apply qMul_congr (qEq_refl c)
        refine qEq_trans (qAdd_congr (qEq_symm (qOne_mul yMax)) (qEq_refl _)) ?_
        refine qEq_trans (qEq_symm (qAdd_mul qOne (qOfNat (heavyCount thr c A)) yMax)) ?_
        exact qMul_congr (qEq_symm (qOfNat_add 1 (heavyCount thr c A))) (qEq_refl yMax)
      refine qLe_trans (qLe_of_eq (qEq_trans (qEq_symm (qAdd_assoc _ _ _))
        (qEq_trans (qAdd_congr (qAdd_comm _ _) (qEq_refl _)) (qAdd_assoc _ _ _)))) ?_
      exact qAdd_le_add h1 (qLe_of_eq h2)
    · simp only [hcond, ↓reduceIte, Nat.zero_add]
      have hterm : qMul c (qSub qOne a) ≼ thr := qLe_of_lt (qNot_le_iff_lt.mp hcond)
      have hcomb := qAdd_le_add hterm hA
      refine qLe_trans hcomb ?_
      exact qLe_of_eq (qEq_trans (qEq_symm (qAdd_assoc thr _ _))
        (qAdd_congr hlen_thr (qEq_refl _)))

theorem failSum_lower_bound {p : Q} (hp0 : qZero ≼ p) (hp1 : p ≼ qOne)
    (T : Nat) (hT : 0 < T) (B A : List Q)
    (hBnn : ∀ b ∈ B, qZero ≼ b) (hBpos : qZero ≺ qSum B)
    (hp4T : qMul (qOfNat (2 * T)) p ≼ qOne) :
    qMul (qOfNat (heavyCount (qSum B) (qOfNat (2 * T)) A))
         (qSub qOne (qMul (qOfNat (2 * T)) p)) ≼
    failSum p B A := by
  let c := qOfNat (2 * T)
  let r := qSub qOne (qMul c p)
  have hr0 : qZero ≼ r := qSub_nonneg_iff.mpr hp4T
  induction A with
  | nil =>
    unfold heavyCount failSum
    exact qLe_of_eq (qZero_mul r)
  | cons a A ih =>
    unfold heavyCount failSum
    have hfail_nn : qZero ≼ qSub qOne (probGe p (qSub qOne a) B) :=
      qSub_nonneg_iff.mpr (probGe_le_one hp0 hp1 _ _)
    by_cases hcond : qSum B ≼ qMul c (qSub qOne a)
    · have hcond' : qSum B ≼ qMul (qOfNat (2 * T)) (qSub qOne a) := hcond
      simp only [hcond', ↓reduceIte]
      have hcpos : qZero ≺ c := by
        unfold c qLt qZero qOfNat; simp only [Int.zero_mul]; omega
      have h1a_pos : qZero ≺ qSub qOne a := by
        have hlt : qZero ≺ qMul c (qSub qOne a) := qLt_of_lt_of_le hBpos hcond
        have hzero : qMul c qZero ≈ qZero := qMul_zero c
        exact qLt_of_mul_lt_mul_left hcpos (qLt_of_le_of_lt (qLe_of_eq hzero) hlt)
      -- By Markov: (1 - a) * probGe p (1 - a) B ≤ p * qSum B ≤ p * (c * (1 - a)) = (1 - a) * (c * p)
      have hm := probGe_markov hp0 hp1 h1a_pos B hBnn
      have hmul : qMul (qSub qOne a) (probGe p (qSub qOne a) B) ≼
                  qMul (qSub qOne a) (qMul c p) := by
        refine qLe_trans hm ?_
        refine qLe_trans (qMul_le_mul_of_nonneg_left hp0 hcond) (qLe_of_eq ?_)
        exact qEq_trans (qEq_symm (qMul_assoc p c _))
          (qEq_trans (qMul_comm (qMul p c) _) (qMul_congr (qEq_refl _) (qMul_comm p c)))
      have hprob_le : probGe p (qSub qOne a) B ≼ qMul c p :=
        qLe_of_mul_le_mul_left h1a_pos hmul
      have hterm : r ≼ qSub qOne (probGe p (qSub qOne a) B) :=
        qSub_le_sub (qLe_refl qOne) hprob_le
      have hsplit : qMul (qOfNat (1 + heavyCount (qSum B) c A)) r ≈
                    qAdd r (qMul (qOfNat (heavyCount (qSum B) c A)) r) := by
        refine qEq_trans (qMul_congr (qOfNat_add 1 _) (qEq_refl r)) ?_
        exact qEq_trans (qAdd_mul qOne _ r) (qAdd_congr (qOne_mul r) (qEq_refl _))
      exact qLe_trans (qLe_of_eq hsplit) (qAdd_le_add hterm ih)
    · have hcond' : ¬(qSum B ≼ qMul (qOfNat (2 * T)) (qSub qOne a)) := hcond
      simp only [hcond', ↓reduceIte, Nat.zero_add]
      exact qLe_trans (qLe_of_eq (qEq_symm (qZero_add _))) (qAdd_le_add hfail_nn ih)

theorem list_last_mem_of_nonempty {α : Type} : ∀ (l : List α), 0 < l.length →
    ∃ x, x ∈ l ∧ (∀ y, l = [y] → x = y) := by
  intro l hl
  cases l with
  | nil => simp at hl
  | cons a as => exact ⟨a, List.Mem.head _, fun y hy => by cases hy; rfl⟩

theorem isDesc_has_min (A : List Q) (hA : 0 < A.length) (hdesc : isDesc A) :
    ∃ aMin, aMin ∈ A ∧ ∀ a ∈ A, aMin ≼ a := by
  induction A with
  | nil => simp at hA
  | cons x xs ih =>
    cases xs with
    | nil =>
      refine ⟨x, List.Mem.head _, fun a ha => ?_⟩
      simp at ha; rw [ha]; exact qLe_refl x
    | cons y ys =>
      have ⟨hyx, hdesc'⟩ := hdesc
      have ⟨aMin, hmem, hle⟩ := ih (by simp) hdesc'
      refine ⟨aMin, List.Mem.tail _ hmem, fun a ha => ?_⟩
      cases ha with
      | head => exact qLe_trans (hle y (List.Mem.head _)) hyx
      | tail _ hm => exact hle a hm

/-- Theorem 2 (Global Optimality of Minimal Spreading in the Binomial Model):
    For every integer budget T ≥ 1, every n ≥ T (independent of n!), every rational
    access probability p ∈ [0, 1/(4T)], and EVERY nonnegative storage allocation
    xs of length n with ∑ x_i ≤ T:
      Pr_p(∑_{i ∈ R} x_i ≥ 1) ≤ 1 - (1 - p)^T.
    Equality is attained by minimal spreading (Theorem `minimal_spreading_attains`). -/
theorem minimal_spreading_optimal (T : Nat) (hT : 0 < T)
    {p : Q} (hp0 : qZero ≼ p) (hp4T : qMul (qOfNat (4 * T)) p ≼ qOne)
    (xs : List Q) (hlen : T ≤ xs.length)
    (hx : ∀ x ∈ xs, qZero ≼ x) (hsum : qSum xs ≼ qOfNat T) :
    probGe p qOne xs ≼ qSub qOne (qPow (qSub qOne p) T) := by
  -- First deduce p ≤ 1 and 2*T*p ≤ 1 from 4*T*p ≤ 1
  have h1_le_4T : qOne ≼ qOfNat (4 * T) := qOfNat_le (m := 1) (n := 4 * T) (by omega)
  have hp1 : p ≼ qOne :=
    qLe_trans (qLe_of_eq (qEq_symm (qOne_mul p)))
      (qLe_trans (qMul_le_mul_of_nonneg_right hp0 h1_le_4T) hp4T)
  have hp2T : qMul (qOfNat (2 * T)) p ≼ qOne :=
    qLe_trans (qMul_le_mul_of_nonneg_right hp0 (qOfNat_le (by omega))) hp4T
  have hq0 : qZero ≼ qSub qOne p := qSub_nonneg_iff.mpr hp1
  -- Step 1: Cap at 1 and sort descending
  let ys := sortDesc (capOne xs)
  have hprob_eq : probGe p qOne ys ≈ probGe p qOne xs :=
    qEq_trans (sortDesc_probGe p qOne (capOne xs)) (capOne_probGe (qLe_refl qOne) xs hx)
  refine qLe_trans (qLe_of_eq (qEq_symm hprob_eq)) ?_
  have hys_len : ys.length = xs.length := by
    simp [ys, sortDesc_length, capOne_length]
  have hys_sum : qSum ys ≼ qOfNat T :=
    qLe_trans (qLe_of_eq (sortDesc_sum _)) (qLe_trans (capOne_sum_le xs) hsum)
  have hys_nn : ∀ y ∈ ys, qZero ≼ y := fun y hy =>
    capOne_nonneg hx y (sortDesc_mem.mp hy)
  have hys_le1 : ∀ y ∈ ys, y ≼ qOne := fun y hy =>
    capOne_le_one xs y (sortDesc_mem.mp hy)
  have hys_desc : isDesc ys := sortDesc_isDesc _
  -- Step 2: Split ys into A = take T ys and B = drop T ys
  let A := ys.take T
  let B := ys.drop T
  have hAB : A ++ B = ys := List.take_append_drop T ys
  have hAlen : A.length = T := by
    simp [A, List.length_take]; omega
  have hAnn : ∀ a ∈ A, qZero ≼ a := fun a ha => hys_nn a (hAB ▸ List.mem_append_left B ha)
  have hBnn : ∀ b ∈ B, qZero ≼ b := fun b hb => hys_nn b (hAB ▸ List.mem_append_right A hb)
  have hAB_desc : isDesc (A ++ B) := by rw [hAB]; exact hys_desc
  have hA_desc : isDesc A := by
    have : ∀ (l1 l2 : List Q), isDesc (l1 ++ l2) → isDesc l1 := by
      intro l1 l2
      induction l1 with
      | nil => intro _; trivial
      | cons u us ih =>
        cases us with
        | nil => intro _; trivial
        | cons v vs =>
          intro h
          exact ⟨h.1, ih h.2⟩
    exact this A B hAB_desc
  rw [← hAB]
  -- Subcase 2a: qSum B < 1
  by_cases hBlt : qSum B ≺ qOne
  · have hPB0 : probGe p qOne B ≈ qZero := probGe_eq_zero_of_sum_lt B hBnn hBlt
    have happ := probGe_append_le hp0 hp1 qOne A B
    rw [hAlen] at happ
    refine qLe_trans happ ?_
    exact qLe_of_eq (qEq_trans (qAdd_congr (qEq_refl _) (qEq_trans (qMul_congr (qEq_refl _) hPB0) (qMul_zero _)))
                               (qAdd_zero _))
  -- Subcase 2b: 1 ≤ qSum B
  · have hBge1 : qOne ≼ qSum B := by
      cases qLe_total qOne (qSum B) with
      | inl h => exact h
      | inr h =>
        unfold qLe at h ⊢; unfold qLt at hBlt; omega
    have hBpos : qZero ≺ qSum B := qLt_of_lt_of_le (by show qZero ≺ qOne; decide) hBge1
    -- qSum A + qSum B = qSum ys ≤ T
    have hsumAB : qAdd (qSum A) (qSum B) ≼ qOfNat T :=
      qLe_trans (qLe_of_eq (qEq_symm (qSum_append A B))) (by rw [hAB]; exact hys_sum)
    have hTB_le_T : qSum B ≼ qOfNat T :=
      qLe_trans (qLe_of_eq (qEq_symm (qZero_add _)))
        (qLe_trans (qAdd_le_add (qSum_nonneg hAnn) (qLe_refl _)) hsumAB)
    -- qSum B ≤ sumOneMinus A (since sumOneMinus A + qSum A = T ≥ qSum B + qSum A)
    have hTB_le_Sy : qSum B ≼ sumOneMinus A := by
      apply qLe_of_add_le_add_right (c := qSum A)
      refine qLe_trans (qLe_of_eq (qAdd_comm (qSum B) (qSum A))) ?_
      refine qLe_trans hsumAB (qLe_of_eq ?_)
      rw [← hAlen]; exact qEq_symm (sumOneMinus_add_qSum A)
    -- Minimum element aMin of A (so yMax = 1 - aMin ≥ 1 - a for all a ∈ A, and yMax ≤ 1 - b for all b ∈ B)
    have ⟨aMin, haMin_mem, haMin_le⟩ := isDesc_has_min A (by omega) hA_desc
    let yMax := qSub qOne aMin
    have hA_ymax : ∀ a ∈ A, qSub qOne a ≼ yMax := fun a ha =>
      qSub_le_sub (qLe_refl qOne) (haMin_le a ha)
    have hB_ymax : ∀ b ∈ B, yMax ≼ qSub qOne b := fun b hb =>
      qSub_le_sub (qLe_refl qOne) (isDesc_append_ge hAB_desc aMin haMin_mem b hb)
    -- 0 < yMax (since 0 < qSum B ≤ sumOneMinus A ≤ T * yMax)
    have hSy_le : sumOneMinus A ≼ qMul (qOfNat T) yMax := by
      rw [← hAlen]; exact sumOneMinus_le_mul_max yMax A hA_ymax
    have hTyMax_pos : qZero ≺ qMul (qOfNat T) yMax :=
      qLt_of_lt_of_le hBpos (qLe_trans hTB_le_Sy hSy_le)
    have hTpos : qZero ≺ qOfNat T := by unfold qLt qZero qOfNat; simp only [Int.zero_mul]; omega
    have hyMax_pos : qZero ≺ yMax :=
      qLt_of_mul_lt_mul_left hTpos (qLt_of_le_of_lt (qLe_of_eq (qMul_zero _)) hTyMax_pos)
    -- Step 4: Counting bound -> qSum B ≤ 2 * k * yMax
    let c := qOfNat (2 * T)
    let k := heavyCount (qSum B) c A
    have hcnn : qZero ≼ c := by unfold c qLe qZero qOfNat; simp only [Int.zero_mul]; omega
    have hcount := counting_bound (qSum B) c yMax (qLe_of_lt hBpos) hcnn A hA_ymax
    rw [hAlen] at hcount
    -- 2*T * qSum B ≤ 2*T * sumOneMinus A ≤ T * qSum B + 2*T * (k * yMax)
    have hc_le : qMul c (qSum B) ≼ qAdd (qMul (qOfNat T) (qSum B)) (qMul c (qMul (qOfNat k) yMax)) :=
      qLe_trans (qMul_le_mul_of_nonneg_left hcnn hTB_le_Sy) hcount
    have hc_split : qMul c (qSum B) ≈ qAdd (qMul (qOfNat T) (qSum B)) (qMul (qOfNat T) (qSum B)) := by
      have h2T : c ≈ qAdd (qOfNat T) (qOfNat T) := by
        unfold c; rw [Nat.two_mul]; exact qOfNat_add T T
      exact qEq_trans (qMul_congr h2T (qEq_refl _)) (qAdd_mul _ _ _)
    have hT_TB_le : qMul (qOfNat T) (qSum B) ≼ qMul c (qMul (qOfNat k) yMax) := by
      apply qLe_of_add_le_add_right (c := qMul (qOfNat T) (qSum B))
      refine qLe_trans (qLe_of_eq (qEq_symm hc_split)) ?_
      exact qLe_trans hc_le (qLe_of_eq (qAdd_comm _ _))
    have hc_fact : qMul c (qMul (qOfNat k) yMax) ≈ qMul (qOfNat T) (qMul (qOfNat 2) (qMul (qOfNat k) yMax)) := by
      have h2T : c ≈ qMul (qOfNat T) (qOfNat 2) := by
        unfold c; rw [Nat.mul_comm]; exact qOfNat_mul T 2
      exact qEq_trans (qMul_congr h2T (qEq_refl _)) (qMul_assoc _ _ _)
    have hTB_le_2ky : qSum B ≼ qMul (qOfNat 2) (qMul (qOfNat k) yMax) :=
      qLe_of_mul_le_mul_left hTpos (qLe_trans hT_TB_le (qLe_of_eq hc_fact))
    -- Step 4b: failSum lower bound
    have hfail := failSum_lower_bound hp0 hp1 T hT B A hBnn hBpos hp2T
    -- Multiply by 2 * yMax > 0:
    -- qSum B * (1 - 2*T*p) ≤ (2 * k * yMax) * (1 - 2*T*p) = (2 * yMax) * (k * (1 - 2*T*p)) ≤ (2 * yMax) * failSum p B A
    let twoY := qMul (qOfNat 2) yMax
    have htwoY_pos : qZero ≺ twoY := qMul_pos (by unfold qLt qZero qOfNat; simp) hyMax_pos
    have hr0 : qZero ≼ qSub qOne (qMul c p) := qSub_nonneg_iff.mpr hp2T
    have hLHS : qMul (qSum B) (qSub qOne (qMul c p)) ≼ qMul twoY (failSum p B A) := by
      refine qLe_trans (qMul_le_mul_of_nonneg_right hr0 hTB_le_2ky) ?_
      have heq : qMul (qMul (qOfNat 2) (qMul (qOfNat k) yMax)) (qSub qOne (qMul c p)) ≈
                 qMul twoY (qMul (qOfNat k) (qSub qOne (qMul c p))) := by
        refine qEq_trans (qMul_congr (qEq_trans (qEq_symm (qMul_assoc _ _ _))
          (qEq_trans (qMul_congr (qEq_refl _) (qEq_refl _))
            (qEq_trans (qMul_congr (qMul_comm (qOfNat 2) (qOfNat k)) (qEq_refl _))
              (qEq_trans (qMul_assoc (qOfNat k) (qOfNat 2) yMax) (qMul_comm (qOfNat k) twoY))))) (qEq_refl _)) ?_
        exact qMul_assoc twoY (qOfNat k) _
      exact qLe_trans (qLe_of_eq heq) (qMul_le_mul_of_nonneg_left (qLe_of_lt htwoY_pos) hfail)
    -- Step 5: Second-order Markov on B: yMax * probGe p 1 B ≤ p^2 * (qSum B)^2
    have hsec := probGe_second_order hp0 hp1 (by show qZero ≺ qOne; decide) hyMax_pos B hBnn hB_ymax
    have hyPB : qMul yMax (probGe p qOne B) ≼ qMul (qMul p p) (qMul (qSum B) (qSum B)) :=
      qLe_trans (qLe_of_eq (qMul_congr (qEq_symm (qOne_mul yMax)) (qEq_refl _))) hsec
    -- Step 6: Combine! 2*yMax * ((1-p) * probGe p 1 B) ≤ 2 * (1-p) * p^2 * TB^2 ≤ 2 * p^2 * TB^2
    --         ≤ p * TB * (1 - 2*T*p) ≤ 2*yMax * (p * failSum p B A)
    have hq_le1 : qSub qOne p ≼ qOne :=
      qLe_trans (qSub_le_sub (qLe_refl qOne) hp0) (qLe_of_eq (by unfold qEq qSub qAdd qNeg qOne qZero; simp))
    have hRHS1 : qMul twoY (qMul (qSub qOne p) (probGe p qOne B)) ≼
                 qMul (qOfNat 2) (qMul (qMul p p) (qMul (qSum B) (qSum B))) := by
      have hre : qMul twoY (qMul (qSub qOne p) (probGe p qOne B)) ≈
                 qMul (qOfNat 2) (qMul (qSub qOne p) (qMul yMax (probGe p qOne B))) := by
        refine qEq_trans (qMul_assoc (qOfNat 2) yMax _) ?_
        apply qMul_congr (qEq_refl _)
        exact qEq_trans (qEq_symm (qMul_assoc yMax (qSub qOne p) _))
          (qEq_trans (qMul_congr (qMul_comm yMax (qSub qOne p)) (qEq_refl _))
                     (qMul_assoc (qSub qOne p) yMax _))
      refine qLe_trans (qLe_of_eq hre) ?_
      apply qMul_le_mul_of_nonneg_left (by unfold qLe qZero qOfNat; simp)
      refine qLe_trans (qMul_le_mul_of_nonneg_left hq0 hyPB) ?_
      exact qLe_trans (qMul_le_mul_of_nonneg_right
        (qMul_nonneg (qMul_nonneg hp0 hp0) (qMul_nonneg (qLe_of_lt hBpos) (qLe_of_lt hBpos))) hq_le1)
        (qLe_of_eq (qOne_mul _))
    -- 2 * p * qSum B ≤ 2 * T * p ≤ 1 - 2 * T * p (from 4 * T * p ≤ 1)
    have h2pTB : qMul (qOfNat 2) (qMul p (qSum B)) ≼ qSub qOne (qMul c p) := by
      have h1 : qMul (qOfNat 2) (qMul p (qSum B)) ≼ qMul c p := by
        have h2p : qMul (qOfNat 2) (qMul p (qSum B)) ≼ qMul (qOfNat 2) (qMul p (qOfNat T)) :=
          qMul_le_mul_of_nonneg_left (by unfold qLe qZero qOfNat; simp)
            (qMul_le_mul_of_nonneg_left hp0 hTB_le_T)
        refine qLe_trans h2p (qLe_of_eq ?_)
        have hc2 : c ≈ qMul (qOfNat 2) (qOfNat T) := qOfNat_mul 2 T
        refine qEq_trans (qEq_symm (qMul_assoc (qOfNat 2) p (qOfNat T))) ?_
        refine qEq_trans (qMul_congr (qMul_comm (qOfNat 2) p) (qEq_refl _)) ?_
        refine qEq_trans (qMul_assoc p (qOfNat 2) (qOfNat T)) ?_
        exact qEq_trans (qMul_comm p _) (qMul_congr (qEq_symm hc2) (qEq_refl p))
      have h2 : qMul c p ≼ qSub qOne (qMul c p) := by
        apply qAdd_le_iff_le_sub.mp
        have h4 : qAdd (qMul c p) (qMul c p) ≈ qMul (qOfNat (4 * T)) p := by
          have hc4 : qAdd c c ≈ qOfNat (4 * T) := by
            unfold c; rw [show 4 * T = 2 * T + 2 * T by omega]; exact qEq_symm (qOfNat_add _ _)
          exact qEq_trans (qEq_symm (qAdd_mul c c p)) (qMul_congr hc4 (qEq_refl p))
        exact qLe_trans (qLe_of_eq h4) hp4T
      exact qLe_trans h1 h2
    -- Multiply by p * qSum B ≥ 0
    have hmid : qMul (qOfNat 2) (qMul (qMul p p) (qMul (qSum B) (qSum B))) ≼
                qMul twoY (qMul p (failSum p B A)) := by
      have hre1 : qMul (qOfNat 2) (qMul (qMul p p) (qMul (qSum B) (qSum B))) ≈
                  qMul (qMul p (qSum B)) (qMul (qOfNat 2) (qMul p (qSum B))) := by
        -- pure commutativity & associativity
        unfold qEq qMul; simp only [Int.natCast_mul]; ac_rfl
      have hre2 : qMul (qMul p (qSum B)) (qSub qOne (qMul c p)) ≈
                  qMul p (qMul (qSum B) (qSub qOne (qMul c p))) := qMul_assoc p (qSum B) _
      have hre3 : qMul p (qMul twoY (failSum p B A)) ≈
                  qMul twoY (qMul p (failSum p B A)) :=
        qEq_trans (qEq_symm (qMul_assoc p twoY _))
          (qEq_trans (qMul_congr (qMul_comm p twoY) (qEq_refl _)) (qMul_assoc twoY p _))
      refine qLe_trans (qLe_of_eq hre1) ?_
      refine qLe_trans (qMul_le_mul_of_nonneg_left (qMul_nonneg hp0 (qLe_of_lt hBpos)) h2pTB) ?_
      refine qLe_trans (qLe_of_eq hre2) ?_
      exact qLe_trans (qMul_le_mul_of_nonneg_left hp0 hLHS) (qLe_of_eq hre3)
    -- Cancel twoY > 0: (1 - p) * probGe p 1 B ≤ p * failSum p B A
    have hkey : qMul (qSub qOne p) (probGe p qOne B) ≼ qMul p (failSum p B A) :=
      qLe_of_mul_le_mul_left htwoY_pos (qLe_trans hRHS1 hmid)
    -- Multiply by (1 - p)^(T - 1) ≥ 0 and combine with probGe_decomp!
    have hdecomp := probGe_decomp hp0 hp1 A B (by omega)
    rw [hAlen] at hdecomp
    have hpow_split : qPow (qSub qOne p) T ≈ qMul (qPow (qSub qOne p) (T - 1)) (qSub qOne p) := by
      cases T with
      | zero => omega
      | succ T' => exact qMul_comm _ _
    have hkey2 : qMul (qPow (qSub qOne p) T) (probGe p qOne B) ≼
                 qMul p (qMul (qPow (qSub qOne p) (T - 1)) (failSum p B A)) := by
      have hl : qMul (qPow (qSub qOne p) T) (probGe p qOne B) ≈
                qMul (qPow (qSub qOne p) (T - 1)) (qMul (qSub qOne p) (probGe p qOne B)) :=
        qEq_trans (qMul_congr hpow_split (qEq_refl _)) (qMul_assoc _ _ _)
      have hr : qMul (qPow (qSub qOne p) (T - 1)) (qMul p (failSum p B A)) ≈
                qMul p (qMul (qPow (qSub qOne p) (T - 1)) (failSum p B A)) :=
        qEq_trans (qEq_symm (qMul_assoc _ p _))
          (qEq_trans (qMul_congr (qMul_comm _ p) (qEq_refl _)) (qMul_assoc p _ _))
      exact qLe_trans (qLe_of_eq hl)
        (qLe_trans (qMul_le_mul_of_nonneg_left (qPow_nonneg hq0 (T - 1)) hkey) (qLe_of_eq hr))
    apply qLe_of_add_le_add_right (c := qMul p (qMul (qPow (qSub qOne p) (T - 1)) (failSum p B A)))
    exact qLe_trans hdecomp (qAdd_le_add (qLe_refl _) hkey2)

-- ============================================================================
-- Section 4: Sharp Asymptotic Converse via Chebyshev's Inequality
-- ============================================================================

/-- Exact expectation E[f(Z)] for Z ~ Binomial(n, p), defined recursively. -/
def binExp (p : Q) (f : Nat → Q) : Nat → Q
  | 0 => f 0
  | n + 1 => qAdd (qMul p (binExp p (fun j => f (j + 1)) n))
                  (qMul (qSub qOne p) (binExp p f n))

theorem binExp_congr (p : Q) {f g : Nat → Q} (h : ∀ j, f j ≈ g j) :
    ∀ n, binExp p f n ≈ binExp p g n
  | 0 => h 0
  | n + 1 =>
    qAdd_congr (qMul_congr (qEq_refl p) (binExp_congr p (fun j => h (j + 1)) n))
               (qMul_congr (qEq_refl _) (binExp_congr p h n))

theorem binExp_const (p c : Q) : ∀ n, binExp p (fun _ => c) n ≈ c
  | 0 => qEq_refl c
  | n + 1 => by
    unfold binExp
    refine qEq_trans (qAdd_congr (qMul_congr (qEq_refl p) (binExp_const p c n))
                                 (qMul_congr (qEq_refl _) (binExp_const p c n))) ?_
    refine qEq_trans (qEq_symm (qAdd_mul p (qSub qOne p) c)) ?_
    exact qEq_trans (qMul_congr (qEq_trans (qAdd_comm p _) (qSub_add_cancel qOne p)) (qEq_refl c)) (qOne_mul c)

theorem binExp_add (p : Q) (f g : Nat → Q) :
    ∀ n, binExp p (fun j => qAdd (f j) (g j)) n ≈ qAdd (binExp p f n) (binExp p g n)
  | 0 => qEq_refl _
  | n + 1 => by
    unfold binExp
    refine qEq_trans (qAdd_congr (qMul_congr (qEq_refl p) (binExp_add p (fun j => f (j + 1)) (fun j => g (j + 1)) n))
                                 (qMul_congr (qEq_refl _) (binExp_add p f g n))) ?_
    refine qEq_trans (qAdd_congr (qMul_add p _ _) (qMul_add (qSub qOne p) _ _)) ?_
    let A1 := qMul p (binExp p (fun j => f (j + 1)) n)
    let B1 := qMul p (binExp p (fun j => g (j + 1)) n)
    let A2 := qMul (qSub qOne p) (binExp p f n)
    let B2 := qMul (qSub qOne p) (binExp p g n)
    refine qEq_trans (qAdd_assoc A1 B1 _) ?_
    refine qEq_trans (qAdd_congr (qEq_refl A1)
      (qEq_trans (qEq_symm (qAdd_assoc B1 A2 B2))
        (qEq_trans (qAdd_congr (qAdd_comm B1 A2) (qEq_refl B2))
          (qAdd_assoc A2 B1 B2)))) ?_
    exact qEq_symm (qAdd_assoc A1 A2 _)

theorem binExp_mul (p c : Q) (f : Nat → Q) :
    ∀ n, binExp p (fun j => qMul c (f j)) n ≈ qMul c (binExp p f n)
  | 0 => qEq_refl _
  | n + 1 => by
    unfold binExp
    refine qEq_trans (qAdd_congr (qMul_congr (qEq_refl p) (binExp_mul p c (fun j => f (j + 1)) n))
                                 (qMul_congr (qEq_refl _) (binExp_mul p c f n))) ?_
    refine qEq_trans (qAdd_congr
      (qEq_trans (qEq_symm (qMul_assoc p c _)) (qEq_trans (qMul_congr (qMul_comm p c) (qEq_refl _)) (qMul_assoc c p _)))
      (qEq_trans (qEq_symm (qMul_assoc _ c _)) (qEq_trans (qMul_congr (qMul_comm _ c) (qEq_refl _)) (qMul_assoc c _ _)))) ?_
    exact qEq_symm (qMul_add c _ _)

theorem binExp_mono {p : Q} (hp0 : qZero ≼ p) (hp1 : p ≼ qOne)
    {f g : Nat → Q} (h : ∀ j, f j ≼ g j) :
    ∀ n, binExp p f n ≼ binExp p g n
  | 0 => h 0
  | n + 1 =>
    qAdd_le_add (qMul_le_mul_of_nonneg_left hp0 (binExp_mono hp0 hp1 (fun j => h (j + 1)) n))
                (qMul_le_mul_of_nonneg_left (qSub_nonneg_iff.mpr hp1) (binExp_mono hp0 hp1 h n))

/-- Exact variance identity for Z ~ Binomial(n, p):
    E[(Z - n*p)^2] = n * p * (1 - p). -/
theorem binExp_var (p : Q) :
    ∀ n, binExp p (fun j => qMul (qSub (qOfNat j) (qMul (qOfNat n) p))
                                 (qSub (qOfNat j) (qMul (qOfNat n) p))) n ≈
         qMul (qOfNat n) (qMul p (qSub qOne p))
  | 0 => by
    unfold binExp
    have h0 : qSub (qOfNat 0) (qMul (qOfNat 0) p) ≈ qZero :=
      qEq_trans (qSub_congr (qEq_refl qZero) (qZero_mul p)) (qAdd_neg_self qZero)
    exact qEq_trans (qMul_congr h0 h0) (qEq_trans (qZero_mul qZero) (qEq_symm (qZero_mul _)))
  | n + 1 => by
    unfold binExp
    let q := qSub qOne p
    let μ := qMul (qOfNat n) p
    let f1 : Nat → Q := fun j => qSub (qOfNat j) μ
    -- For j + 1: (j + 1) - (n + 1)*p = (j - n*p) + (1 - p) = f1 j + q
    have hshift1 : ∀ j, qSub (qOfNat (j + 1)) (qMul (qOfNat (n + 1)) p) ≈ qAdd (f1 j) q := by
      intro j
      unfold f1 μ q qEq qSub qAdd qNeg qOfNat qOne qMul
      simp only [Int.natCast_mul, Int.neg_mul, Int.add_mul, Int.mul_assoc, Int.one_mul]
      have hj : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
      have hn : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      have h1 : ((1 : Nat) : Int) = 1 := rfl
      rw [hj, hn, h1]
      simp only [Int.add_mul, Int.one_mul, Int.neg_add]
      omega
    -- For j: j - (n + 1)*p = (j - n*p) - p = f1 j - p
    have hshift0 : ∀ j, qSub (qOfNat j) (qMul (qOfNat (n + 1)) p) ≈ qSub (f1 j) p := by
      intro j
      unfold f1 μ qEq qSub qAdd qNeg qOfNat qMul
      simp only [Int.natCast_mul, Int.neg_mul, Int.add_mul, Int.mul_assoc]
      have hn : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      have h1 : ((1 : Nat) : Int) = 1 := rfl
      rw [hn, h1]
      simp only [Int.add_mul, Int.one_mul, Int.neg_add]
      have : ∀ (a b c : Int), a + (b + c) = a + b + c := fun a b c => by omega
      rw [this]
    -- Square expansions:
    -- (f1 j + q)^2 = (f1 j)^2 + 2*q*(f1 j) + q^2
    -- (f1 j - p)^2 = (f1 j)^2 - 2*p*(f1 j) + p^2
    -- Combine: p * (f1 j + q)^2 + q * (f1 j - p)^2 = (p+q)*(f1 j)^2 + 2*(p*q - q*p)*(f1 j) + (p*q^2 + q*p^2)
    -- = (f1 j)^2 + p*q!
    have hcomb : ∀ j,
        qAdd (qMul p (qMul (qSub (qOfNat (j + 1)) (qMul (qOfNat (n + 1)) p))
                           (qSub (qOfNat (j + 1)) (qMul (qOfNat (n + 1)) p))))
             (qMul q (qMul (qSub (qOfNat j) (qMul (qOfNat (n + 1)) p))
                           (qSub (qOfNat j) (qMul (qOfNat (n + 1)) p)))) ≈
        qAdd (qMul (f1 j) (f1 j)) (qMul p q) := by
      intro j
      let d := f1 j
      have h1 := qMul_congr (hshift1 j) (hshift1 j)
      have h0 := qMul_congr (hshift0 j) (hshift0 j)
      refine qEq_trans (qAdd_congr (qMul_congr (qEq_refl p) h1) (qMul_congr (qEq_refl q) h0)) ?_
      -- Now pure polynomial identity in d, p, q with p + q = 1:
      -- p*(d + q)^2 + q*(d - p)^2 = d^2 + p*q
      have hsq1 : qMul (qAdd d q) (qAdd d q) ≈ qAdd (qMul d d) (qAdd (qMul (qOfNat 2) (qMul q d)) (qMul q q)) := by
        refine qEq_trans (qAdd_mul d q (qAdd d q)) ?_
        refine qEq_trans (qAdd_congr (qMul_add d d q) (qMul_add q d q)) ?_
        refine qEq_trans (qAdd_assoc (qMul d d) (qMul d q) _) ?_
        apply qAdd_congr (qEq_refl _)
        refine qEq_trans (qEq_symm (qAdd_assoc (qMul d q) (qMul q d) (qMul q q))) ?_
        apply qAdd_congr _ (qEq_refl _)
        refine qEq_trans (qAdd_congr (qMul_comm d q) (qEq_refl _)) ?_
        have h2 : qOfNat 2 ≈ qAdd qOne qOne := qOfNat_add 1 1
        exact qEq_symm (qEq_trans (qMul_congr h2 (qEq_refl _))
          (qEq_trans (qAdd_mul qOne qOne _) (qAdd_congr (qOne_mul _) (qOne_mul _))))
      have hsq0 : qMul (qSub d p) (qSub d p) ≈ qAdd (qMul d d) (qAdd (qNeg (qMul (qOfNat 2) (qMul p d))) (qMul p p)) := by
        have hneg_mul : ∀ a b : Q, qMul (qNeg a) b ≈ qNeg (qMul a b) := fun a b => by
          unfold qEq qMul qNeg; simp [Int.neg_mul]
        have hmul_neg : ∀ a b : Q, qMul a (qNeg b) ≈ qNeg (qMul a b) := fun a b => by
          unfold qEq qMul qNeg; simp [Int.mul_neg]
        have hneg_neg : ∀ a b : Q, qMul (qNeg a) (qNeg b) ≈ qMul a b := fun a b => by
          unfold qEq qMul qNeg; simp [Int.neg_mul, Int.mul_neg, Int.neg_neg]
        unfold qSub
        refine qEq_trans (qAdd_mul d (qNeg p) (qAdd d (qNeg p))) ?_
        refine qEq_trans (qAdd_congr (qMul_add d d (qNeg p)) (qMul_add (qNeg p) d (qNeg p))) ?_
        refine qEq_trans (qAdd_assoc (qMul d d) (qMul d (qNeg p)) _) ?_
        apply qAdd_congr (qEq_refl _)
        refine qEq_trans (qEq_symm (qAdd_assoc (qMul d (qNeg p)) (qMul (qNeg p) d) (qMul (qNeg p) (qNeg p)))) ?_
        apply qAdd_congr _ (hneg_neg p p)
        have hneg_congr : ∀ {a b : Q}, a ≈ b → qNeg a ≈ qNeg b := fun {a b} h => by
          unfold qEq qNeg at *; simp only [Int.neg_mul]; omega
        refine qEq_trans (qAdd_congr (qEq_trans (hmul_neg d p) (hneg_congr (qMul_comm d p)))
                                     (hneg_mul p d)) ?_
        -- -(p*d) + -(p*d) = -(2 * (p*d))
        unfold qEq qAdd qNeg qMul qOfNat
        simp only [Int.natCast_mul, Int.neg_mul, Int.add_mul, Int.mul_assoc]
        have h2 : ((2 : Nat) : Int) = 2 := rfl
        have h1 : ((1 : Nat) : Int) = 1 := rfl
        rw [h2, h1]
        simp only [Int.one_mul]
        omega
      refine qEq_trans (qAdd_congr (qMul_congr (qEq_refl p) hsq1) (qMul_congr (qEq_refl q) hsq0)) ?_
      -- Expand p*(d^2 + 2*q*d + q^2) + q*(d^2 - 2*p*d + p^2)
      -- = (p+q)*d^2 + (p*(2*q*d) + q*(-(2*p*d))) + (p*q^2 + q*p^2)
      -- = d^2 + 0 + p*q*(q+p) = d^2 + p*q
      let D2 := qMul d d
      let T1 := qMul (qOfNat 2) (qMul q d)
      let T0 := qNeg (qMul (qOfNat 2) (qMul p d))
      have hexp1 : qMul p (qAdd D2 (qAdd T1 (qMul q q))) ≈
                   qAdd (qMul p D2) (qAdd (qMul p T1) (qMul p (qMul q q))) :=
        qEq_trans (qMul_add p D2 _) (qAdd_congr (qEq_refl _) (qMul_add p T1 _))
      have hexp0 : qMul q (qAdd D2 (qAdd T0 (qMul p p))) ≈
                   qAdd (qMul q D2) (qAdd (qMul q T0) (qMul q (qMul p p))) :=
        qEq_trans (qMul_add q D2 _) (qAdd_congr (qEq_refl _) (qMul_add q T0 _))
      refine qEq_trans (qAdd_congr hexp1 hexp0) ?_
      have hrearr : ∀ a1 b1 c1 a2 b2 c2 : Q,
          qAdd (qAdd a1 (qAdd b1 c1)) (qAdd a2 (qAdd b2 c2)) ≈
          qAdd (qAdd a1 a2) (qAdd (qAdd b1 b2) (qAdd c1 c2)) := by
        intro a1 b1 c1 a2 b2 c2
        have h4 : ∀ x1 y1 x2 y2 : Q, qAdd (qAdd x1 y1) (qAdd x2 y2) ≈ qAdd (qAdd x1 x2) (qAdd y1 y2) := by
          intro x1 y1 x2 y2
          refine qEq_trans (qAdd_assoc x1 y1 _) ?_
          refine qEq_trans (qAdd_congr (qEq_refl x1)
            (qEq_trans (qEq_symm (qAdd_assoc y1 x2 y2))
              (qEq_trans (qAdd_congr (qAdd_comm y1 x2) (qEq_refl y2))
                (qAdd_assoc x2 y1 y2)))) ?_
          exact qEq_symm (qAdd_assoc x1 x2 _)
        exact qEq_trans (h4 a1 (qAdd b1 c1) a2 (qAdd b2 c2))
                        (qAdd_congr (qEq_refl _) (h4 b1 c1 b2 c2))
      refine qEq_trans (hrearr _ _ _ _ _ _) ?_
      have hpq1 : qAdd p q ≈ qOne := qEq_trans (qAdd_comm p q) (qSub_add_cancel qOne p)
      have hpart1 : qAdd (qMul p D2) (qMul q D2) ≈ D2 :=
        qEq_trans (qEq_symm (qAdd_mul p q D2)) (qEq_trans (qMul_congr hpq1 (qEq_refl D2)) (qOne_mul D2))
      have hpart2 : qAdd (qMul p T1) (qMul q T0) ≈ qZero := by
        unfold T1 T0 qEq qAdd qMul qNeg qZero qOfNat
        simp only [Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.mul_assoc, Int.zero_mul]
        have h2 : ((2 : Nat) : Int) = 2 := rfl
        have h1 : ((1 : Nat) : Int) = 1 := rfl
        rw [h2, h1]; simp only [Int.one_mul, Int.mul_one]
        have e2 : p.num * (2 * (q.num * (d.num * ((q.den : Int) * ((p.den : Int) * (d.den : Int)))))) =
                  q.num * (2 * (p.num * (d.num * ((p.den : Int) * ((q.den : Int) * (d.den : Int)))))) := by ac_rfl
        rw [e2]; exact Int.add_right_neg _
      have hpart3 : qAdd (qMul p (qMul q q)) (qMul q (qMul p p)) ≈ qMul p q := by
        have h1 : qMul p (qMul q q) ≈ qMul (qMul p q) q := qEq_symm (qMul_assoc p q q)
        have h2 : qMul q (qMul p p) ≈ qMul (qMul p q) p := by
          unfold qEq qMul; simp only [Int.natCast_mul]; ac_rfl
        refine qEq_trans (qAdd_congr h1 h2) ?_
        refine qEq_trans (qEq_symm (qMul_add (qMul p q) q p)) ?_
        exact qEq_trans (qMul_congr (qEq_refl _) (qEq_trans (qAdd_comm q p) hpq1)) (qMul_one _)
      exact qEq_trans (qAdd_congr hpart1 (qEq_trans (qAdd_congr hpart2 hpart3) (qZero_add _))) (qEq_refl _)
    -- Now lift hcomb through binExp!
    have hlin : qAdd (qMul p (binExp p (fun j => qMul (qSub (qOfNat (j + 1)) (qMul (qOfNat (n + 1)) p))
                                                      (qSub (qOfNat (j + 1)) (qMul (qOfNat (n + 1)) p))) n))
                     (qMul q (binExp p (fun j => qMul (qSub (qOfNat j) (qMul (qOfNat (n + 1)) p))
                                                      (qSub (qOfNat j) (qMul (qOfNat (n + 1)) p))) n)) ≈
                binExp p (fun j => qAdd (qMul (f1 j) (f1 j)) (qMul p q)) n := by
      refine qEq_trans (qAdd_congr (qEq_symm (binExp_mul p p _ n)) (qEq_symm (binExp_mul p q _ n))) ?_
      exact qEq_trans (qEq_symm (binExp_add p _ _ n)) (binExp_congr p hcomb n)
    refine qEq_trans hlin ?_
    refine qEq_trans (binExp_add p (fun j => qMul (f1 j) (f1 j)) (fun _ => qMul p q) n) ?_
    refine qEq_trans (qAdd_congr (binExp_var p n) (binExp_const p (qMul p q) n)) ?_
    refine qEq_trans (qAdd_congr (qEq_refl _) (qEq_symm (qOne_mul (qMul p q)))) ?_
    refine qEq_trans (qEq_symm (qAdd_mul (qOfNat n) qOne (qMul p q))) ?_
    exact qMul_congr (qEq_symm (qOfNat_add n 1)) (qEq_refl _)

/-- Link between `probGe` on uniform weights `1/k` and `binExp`. -/
theorem probGe_uniform_eq_binExp (p : Q) (k : Nat) (hk : 0 < k) :
    ∀ (n : Nat) (m : Int),
      probGe p ⟨m, k, hk⟩ (List.replicate n ⟨1, k, hk⟩) ≈
      binExp p (fun j => if m ≤ (j : Int) then qOne else qZero) n
  | 0, m => by
    unfold probGe binExp
    simp only [List.replicate_zero]
    have hiff : (⟨m, k, hk⟩ : Q) ≼ qZero ↔ m ≤ (0 : Int) := by
      unfold qLe qZero; simp only [Int.zero_mul]; omega
    by_cases h : m ≤ (0 : Int)
    · simp [h, hiff.mpr h, qEq_refl]
    · simp [h, show ¬((⟨m, k, hk⟩ : Q) ≼ qZero) from fun hc => h (hiff.mp hc), qEq_refl]
  | n + 1, m => by
    simp only [List.replicate_succ, probGe, binExp]
    have hsub : qSub ⟨m, k, hk⟩ ⟨1, k, hk⟩ ≈ ⟨m - 1, k, hk⟩ := by
      unfold qEq qSub qAdd qNeg
      simp only [Int.natCast_mul, Int.neg_mul, Int.one_mul]
      have : (m * (k : Int) + -(k : Int)) * (k : Int) = (m - 1) * ((k : Int) * (k : Int)) := by
        rw [Int.sub_mul, Int.one_mul, Int.add_mul, Int.neg_mul, Int.mul_assoc]; omega
      exact this
    have h1 : probGe p (qSub ⟨m, k, hk⟩ ⟨1, k, hk⟩) (List.replicate n ⟨1, k, hk⟩) ≈
              binExp p (fun j => if m ≤ ((j + 1 : Nat) : Int) then qOne else qZero) n := by
      refine qEq_trans (probGe_congr_thr hsub _) ?_
      refine qEq_trans (probGe_uniform_eq_binExp p k hk n (m - 1)) ?_
      apply binExp_congr; intro j
      have hiff : m - 1 ≤ (j : Int) ↔ m ≤ ((j + 1 : Nat) : Int) := by omega
      by_cases hc : m - 1 ≤ (j : Int)
      · have hc2 : m ≤ ((j + 1 : Nat) : Int) := hiff.mp hc
        simp only [hc, hc2, ↓reduceIte]; exact qEq_refl qOne
      · have hc2 : ¬(m ≤ ((j + 1 : Nat) : Int)) := fun h => hc (hiff.mpr h)
        simp only [hc, hc2, ↓reduceIte]; exact qEq_refl qZero
    exact qAdd_congr (qMul_congr (qEq_refl p) h1)
                     (qMul_congr (qEq_refl _) (probGe_uniform_eq_binExp p k hk n m))

/-- Chebyshev's lower-tail inequality for Z ~ Binomial(n, p):
    If k < n * p, then (n*p - k)^2 * Pr(Z < k) ≤ n * p * (1 - p). -/
theorem binExp_chebyshev {p : Q} (hp0 : qZero ≼ p) (hp1 : p ≼ qOne)
    (n k : Nat) (hknp : qOfNat k ≺ qMul (qOfNat n) p) :
    let d := qSub (qMul (qOfNat n) p) (qOfNat k)
    qMul (qMul d d) (binExp p (fun j => if k ≤ j then qZero else qOne) n) ≼
    qMul (qOfNat n) (qMul p (qSub qOne p)) := by
  intro d
  have hd_pos : qZero ≺ d := qSub_pos_iff.mpr hknp
  have hpt : ∀ j : Nat,
      qMul (qMul d d) (if k ≤ j then qZero else qOne) ≼
      qMul (qSub (qOfNat j) (qMul (qOfNat n) p)) (qSub (qOfNat j) (qMul (qOfNat n) p)) := by
    intro j
    by_cases hkj : k ≤ j
    · simp only [hkj, ↓reduceIte]
      refine qLe_trans (qLe_of_eq (qMul_zero _)) ?_
      -- square of any rational is ≥ 0
      unfold qLe qZero qMul; simp only [Int.zero_mul]
      have h1 : ((1 : Nat) : Int) = 1 := rfl
      rw [h1, Int.mul_one]
      have : ∀ z : Int, 0 ≤ z * z := fun z => by
        by_cases hz : 0 ≤ z
        · exact Int.mul_nonneg hz hz
        · have : 0 ≤ -z := by omega
          have h := Int.mul_nonneg this this
          rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h; exact h
      exact this _
    · simp only [hkj, ↓reduceIte]
      refine qLe_trans (qLe_of_eq (qMul_one _)) ?_
      -- j < k < n*p, so 0 < d = n*p - k ≤ n*p - j, hence d^2 ≤ (n*p - j)^2 = (j - n*p)^2
      have hjk : qOfNat j ≼ qOfNat k := qOfNat_le (by omega)
      have hle : d ≼ qSub (qMul (qOfNat n) p) (qOfNat j) :=
        qSub_le_sub (qLe_refl _) hjk
      have hsq : qMul d d ≼ qMul (qSub (qMul (qOfNat n) p) (qOfNat j))
                                  (qSub (qMul (qOfNat n) p) (qOfNat j)) :=
        qLe_trans (qMul_le_mul_of_nonneg_left (qLe_of_lt hd_pos) hle)
                  (qMul_le_mul_of_nonneg_right (qLe_trans (qLe_of_lt hd_pos) hle) hle)
      have hflip : qMul (qSub (qMul (qOfNat n) p) (qOfNat j)) (qSub (qMul (qOfNat n) p) (qOfNat j)) ≈
                   qMul (qSub (qOfNat j) (qMul (qOfNat n) p)) (qSub (qOfNat j) (qMul (qOfNat n) p)) := by
        have hsub_neg : ∀ a b : Q, qSub a b ≈ qNeg (qSub b a) := fun a b => by
          unfold qEq qSub qAdd qNeg
          simp only [Int.natCast_mul, Int.neg_mul, Int.neg_add, Int.neg_neg]
          have e1 : b.num * (a.den : Int) + -(a.num * (b.den : Int)) = -(a.num * (b.den : Int) + -(b.num * (a.den : Int))) := by omega
          have e2 : (b.den : Int) * (a.den : Int) = (a.den : Int) * (b.den : Int) := Int.mul_comm _ _
          rw [e2, Int.add_comm (-(b.num * (a.den : Int))) (a.num * (b.den : Int))]
        have hnn : ∀ x : Q, qMul (qNeg x) (qNeg x) ≈ qMul x x := fun x => by
          unfold qEq qMul qNeg; simp [Int.neg_mul, Int.mul_neg, Int.neg_neg]
        exact qEq_trans (qMul_congr (hsub_neg _ _) (hsub_neg _ _)) (hnn _)
      exact qLe_trans hsq (qLe_of_eq hflip)
  have hmono := binExp_mono hp0 hp1 hpt n
  refine qLe_trans (qLe_of_eq (qEq_symm (binExp_mul p (qMul d d) _ n))) ?_
  exact qLe_trans hmono (qLe_of_eq (binExp_var p n))

/-- Archimedean property of Q: for any A and positive B > 0, there exists k > 0 with A < k * B. -/
theorem qArchimedean (A B : Q) (hB : qZero ≺ B) :
    ∃ k : Nat, 0 < k ∧ A ≺ qMul (qOfNat k) B := by
  rw [qZero_lt_iff] at hB
  let N : Nat := A.num.natAbs * B.den + 1
  refine ⟨N, by omega, ?_⟩
  unfold qLt qMul qOfNat
  simp only [Int.natCast_mul]
  have h1' : ((1 : Nat) : Int) = 1 := rfl
  rw [h1', Int.one_mul]
  have h1 : A.num ≤ (A.num.natAbs : Int) := Int.le_natAbs
  have h2 : (1 : Int) ≤ B.num := by omega
  have h3 : (1 : Int) ≤ (A.den : Int) := by have := A.den_pos; omega
  have h4 : (0 : Int) ≤ (B.den : Int) := by omega
  have h5 : A.num * (B.den : Int) ≤ (A.num.natAbs : Int) * (B.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 h4
  have h6 : (A.num.natAbs : Int) * (B.den : Int) < (N : Int) := by
    simp only [N]; omega
  have h7 : (N : Int) ≤ (N : Int) * B.num := by
    have := Int.mul_le_mul_of_nonneg_left h2 (show (0 : Int) ≤ (N : Int) by omega)
    simpa using this
  have h8 : (N : Int) * B.num ≤ ((N : Int) * B.num) * (A.den : Int) := by
    have hNn : (0 : Int) ≤ (N : Int) * B.num := Int.mul_nonneg (by omega) (by omega)
    have := Int.mul_le_mul_of_nonneg_left h3 hNn
    simpa using this
  omega

/-- Theorem 3 (Sharp Asymptotic Converse — Optimality of the O(1/T) Scaling):
    For every integer budget T ≥ 2 and every rational access probability p ∈ (1/T, 1)
    (i.e., 1 < T * p and p < 1), there exists k ≥ 1 such that the uniform allocation
    of weight 1/k across n = k * T nodes has total budget T and achieves recovery
    probability strictly greater than minimal spreading 1 - (1 - p)^T. -/
theorem minimal_spreading_fails_above_threshold (T : Nat) (hT : 2 ≤ T)
    {p : Q} (hpT : qOne ≺ qMul (qOfNat T) p) (hp1 : p ≺ qOne) :
    ∃ k : Nat, ∃ hk : 0 < k,
      let xs := List.replicate (k * T) (⟨1, k, hk⟩ : Q)
      qSum xs ≈ qOfNat T ∧
      qSub qOne (qPow (qSub qOne p) T) ≺ probGe p qOne xs := by
  have hTpos : qZero ≺ qOfNat T := by unfold qLt qZero qOfNat; simp only [Int.zero_mul]; omega
  have hp0 : qZero ≺ p := by
    have h01 : qZero ≺ qOne := by decide
    exact qLt_of_mul_lt_mul_left hTpos
      (qLt_of_le_of_lt (qLe_of_eq (qMul_zero _)) (qLt_of_lt_of_le h01 (qLe_of_lt hpT)))
  have hq_pos : qZero ≺ qSub qOne p := qSub_pos_iff.mpr hp1
  let δ := qSub (qMul (qOfNat T) p) qOne
  have hδ_pos : qZero ≺ δ := qSub_pos_iff.mpr hpT
  let qT := qPow (qSub qOne p) T
  have hqT_pos : qZero ≺ qT := qPow_pos hq_pos T
  let denom := qMul (qMul δ δ) qT
  have hdenom_pos : qZero ≺ denom := qMul_pos (qMul_pos hδ_pos hδ_pos) hqT_pos
  let numer := qMul (qOfNat T) (qMul p (qSub qOne p))
  obtain ⟨k, hk, hk_big⟩ := qArchimedean numer denom hdenom_pos
  refine ⟨k, hk, ?_, ?_⟩
  · -- Total budget of k*T copies of 1/k is T
    have hsum_rep : ∀ m : Nat, qSum (List.replicate m (⟨1, k, hk⟩ : Q)) ≈ ⟨(m : Int), k, hk⟩ := by
      intro m
      induction m with
      | zero => unfold qSum qEq qZero; simp
      | succ m ih =>
        simp only [List.replicate_succ, qSum]
        refine qEq_trans (qAdd_congr (qEq_refl _) ih) ?_
        unfold qEq qAdd
        simp only [Int.natCast_mul, Int.one_mul, Int.add_mul, Int.mul_assoc]
        have hm : ((m + 1 : Nat) : Int) = 1 + (m : Int) := by omega
        rw [hm, Int.add_mul, Int.one_mul]
    refine qEq_trans (hsum_rep (k * T)) ?_
    unfold qEq qOfNat
    simp only [Int.natCast_mul]
    ac_rfl
  · -- Recovery probability strictly exceeds 1 - (1 - p)^T
    let u : Q := ⟨1, k, hk⟩
    let n := k * T
    have h1_eq : qOne ≈ (⟨(k : Int), k, hk⟩ : Q) := by
      unfold qEq qOne; simp
    have hprob_eq : probGe p qOne (List.replicate n u) ≈
                    binExp p (fun j => if k ≤ j then qOne else qZero) n := by
      refine qEq_trans (probGe_congr_thr h1_eq _) ?_
      refine qEq_trans (probGe_uniform_eq_binExp p k hk n (k : Int)) ?_
      apply binExp_congr; intro j
      have hiff : (k : Int) ≤ (j : Int) ↔ k ≤ j := by omega
      by_cases hc : k ≤ j
      · simp [hc, hiff.mpr hc, qEq_refl]
      · simp [hc, show ¬((k : Int) ≤ (j : Int)) from fun h => hc (hiff.mp h), qEq_refl]
    -- Fail probability = 1 - probGe ≈ binExp (if k ≤ j then 0 else 1)
    let Psucc := binExp p (fun j => if k ≤ j then qOne else qZero) n
    let Pfail := binExp p (fun j => if k ≤ j then qZero else qOne) n
    have hsum1 : qAdd Psucc Pfail ≈ qOne := by
      refine qEq_trans (qEq_symm (binExp_add p _ _ n)) ?_
      refine qEq_trans (binExp_congr p (fun j => by
        by_cases hc : k ≤ j
        · simp [hc]; exact qAdd_zero qOne
        · simp [hc]; exact qZero_add qOne) n) (binExp_const p qOne n)
    -- Apply Chebyshev for n = k * T, k:
    have hk_pos_q : qZero ≺ qOfNat k := by unfold qLt qZero qOfNat; simp only [Int.zero_mul]; omega
    have hknp : qOfNat k ≺ qMul (qOfNat n) p := by
      have h1 : qOfNat k ≈ qMul (qOfNat k) qOne := qEq_symm (qMul_one _)
      have h2 : qMul (qOfNat n) p ≈ qMul (qOfNat k) (qMul (qOfNat T) p) :=
        qEq_trans (qMul_congr (qOfNat_mul k T) (qEq_refl p)) (qMul_assoc _ _ _)
      exact qLt_of_le_of_lt (qLe_of_eq h1)
        (qLt_of_lt_of_le (qMul_lt_mul_of_pos_left hk_pos_q hpT) (qLe_of_eq (qEq_symm h2)))
    have hcheb := binExp_chebyshev (qLe_of_lt hp0) (qLe_of_lt hp1) n k hknp
    -- Rewrite d = k * δ and n * p * (1 - p) = k * numer
    let d := qSub (qMul (qOfNat n) p) (qOfNat k)
    have hd_eq : d ≈ qMul (qOfNat k) δ := by
      have h1 : qMul (qOfNat n) p ≈ qMul (qOfNat k) (qMul (qOfNat T) p) :=
        qEq_trans (qMul_congr (qOfNat_mul k T) (qEq_refl p)) (qMul_assoc _ _ _)
      have h2 : qOfNat k ≈ qMul (qOfNat k) qOne := qEq_symm (qMul_one _)
      exact qEq_trans (qSub_congr h1 h2) (qEq_symm (qMul_sub (qOfNat k) (qMul (qOfNat T) p) qOne))
    have hnum_eq : qMul (qOfNat n) (qMul p (qSub qOne p)) ≈ qMul (qOfNat k) numer :=
      qEq_trans (qMul_congr (qOfNat_mul k T) (qEq_refl _)) (qMul_assoc _ _ _)
    -- From d^2 * Pfail ≤ k * numer, and d^2 = k * (k * δ^2), cancel k > 0:
    -- k * δ^2 * Pfail ≤ numer < k * δ^2 * qT!
    have hcheb2 : qMul (qOfNat k) (qMul (qOfNat k) (qMul (qMul δ δ) Pfail)) ≼
                  qMul (qOfNat k) numer := by
      have hl : qMul (qOfNat k) (qMul (qOfNat k) (qMul (qMul δ δ) Pfail)) ≈ qMul (qMul d d) Pfail := by
        refine qEq_trans ?_ (qMul_congr (qEq_symm (qMul_congr hd_eq hd_eq)) (qEq_refl Pfail))
        unfold qEq qMul; simp only [Int.natCast_mul]; ac_rfl
      exact qLe_trans (qLe_of_eq hl) (qLe_trans hcheb (qLe_of_eq hnum_eq))
    have hcheb3 : qMul (qOfNat k) (qMul (qMul δ δ) Pfail) ≼ numer :=
      qLe_of_mul_le_mul_left hk_pos_q hcheb2
    have hstrict : qMul (qOfNat k) (qMul (qMul δ δ) Pfail) ≺
                   qMul (qOfNat k) (qMul (qMul δ δ) qT) :=
      qLt_of_le_of_lt hcheb3
        (qLt_of_lt_of_le hk_big (qLe_of_eq (qMul_congr (qEq_refl _) (qEq_refl denom))))
    -- Cancel k * δ^2 > 0 to get Pfail < qT!
    have hPfail_lt : Pfail ≺ qT :=
      qLt_of_mul_lt_mul_left (qMul_pos hδ_pos hδ_pos)
        (qLt_of_mul_lt_mul_left hk_pos_q hstrict)
    -- Therefore 1 - qT < 1 - Pfail ≈ Psucc ≈ probGe!
    have h1 : qSub qOne qT ≺ Psucc := by
      have hsub_lt : qZero ≺ qSub qT Pfail := qSub_pos_iff.mpr hPfail_lt
      have heq : qSub Psucc (qSub qOne qT) ≈ qSub qT Pfail := by
        -- Psucc - (1 - qT) = (1 - Pfail) - (1 - qT) = qT - Pfail
        have hPs : Psucc ≈ qSub qOne Pfail :=
          qEq_trans (qEq_symm (qAdd_sub_cancel Psucc Pfail)) (qSub_congr hsum1 (qEq_refl Pfail))
        refine qEq_trans (qSub_congr hPs (qEq_refl _)) ?_
        unfold qEq qSub qAdd qNeg qOne
        simp only [Int.natCast_mul, Int.neg_mul, Int.add_mul, Int.mul_assoc, Int.one_mul,
                   Int.neg_add, Int.neg_neg]
        have h1' : ((1 : Nat) : Int) = 1 := rfl
        rw [h1']; simp only [Int.one_mul]
        have e1 : (Pfail.den : Int) * ((qT.den : Int) * ((qT.den : Int) * (Pfail.den : Int))) =
                  (qT.den : Int) * ((Pfail.den : Int) * ((qT.den : Int) * (Pfail.den : Int))) := by ac_rfl
        have e2 : Pfail.num * ((qT.den : Int) * ((qT.den : Int) * (Pfail.den : Int))) =
                  Pfail.num * ((qT.den : Int) * ((Pfail.den : Int) * (qT.den : Int))) := by ac_rfl
        have e3 : qT.num * ((Pfail.den : Int) * ((qT.den : Int) * (Pfail.den : Int))) =
                  qT.num * ((Pfail.den : Int) * ((Pfail.den : Int) * (qT.den : Int))) := by ac_rfl
        rw [e1, e2, e3]; omega
      exact qSub_pos_iff.mp (qLt_of_lt_of_le hsub_lt (qLe_of_eq (qEq_symm heq)))
    exact qLt_of_lt_of_le h1 (qLe_of_eq (qEq_symm hprob_eq))

-- ============================================================================
-- Section 5: Axiom Audit
-- ============================================================================

#print axioms probGe_eq_subsetSum
#print axioms minimal_spreading_attains
#print axioms minimal_spreading_optimal_T1
#print axioms minimal_spreading_optimal
#print axioms minimal_spreading_fails_above_threshold

end BinomialStorage
