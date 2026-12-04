import OMAReductions.R_oeis_a262979_R1

-- Step oeis-a262979.R1.H1: hypothesis H1 of reduction oeis-a262979.R1
-- Credit: @IQBoostPlus

namespace PentagonalSums

open OMA.S_oeis_a262979

lemma totient_square {y : ℕ} (hy : 0 < y) :
    Nat.totient (y ^ 2) = y * Nat.totient y := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hy)
  have h := Nat.totient_gcd_mul_totient_mul y y
  rw [Nat.gcd_self] at h
  simpa only [pow_two, mul_assoc, mul_left_comm, mul_comm] using h

def pent (z : ℤ) : ℤ := z * (3 * z - 1) / 2

lemma pent_bounds (z : ℤ) : z ≤ pent z ∧ -z ≤ pent z ∧ 0 ≤ pent z := by
  unfold pent
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have h : -2 * z ≤ z * (3 * z - 1) := by
      nlinarith [mul_nonneg_of_nonpos_of_nonpos hz.le (show z + 1 ≤ 0 by omega)]
    omega
  · norm_num
  · have h : 2 * z ≤ z * (3 * z - 1) := by
      nlinarith [mul_nonneg hz.le (show 0 ≤ z - 1 by omega)]
    omega

lemma finite_representations (n : ℕ) :
    {t : ℕ × ℕ × ℤ | P n t.1 t.2.1 t.2.2}.Finite := by
  apply ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod
    (Set.finite_Icc (-(n : ℤ)) (n : ℤ)))).subset
  rintro ⟨x, y, z⟩ ⟨hy, heq⟩
  change 0 < y at hy
  change (x : ℤ) ^ 4 + (Nat.totient (y ^ 2) : ℤ) + pent z = n at heq
  rw [totient_square hy, ← Nat.cast_pow] at heq
  have bx : x ≤ x ^ 4 := calc
    x ≤ x * x := Nat.le_mul_self x
    _ ≤ (x * x) * (x * x) := Nat.le_mul_self _
    _ = x ^ 4 := by ring
  have by' : y ≤ y * Nat.totient y :=
    Nat.le_mul_of_pos_right y (Nat.totient_pos.mpr hy)
  obtain ⟨hz, hz', hp⟩ := pent_bounds z
  exact ⟨show x ≤ n by omega, show y ≤ n by omega,
    show -(n : ℤ) ≤ z by omega, show z ≤ (n : ℤ) by omega⟩

/-- Count coprime residues using only integer operations in the finite check. -/
def unitsBelow (y : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => unitsBelow y k + if y.gcd k = 1 then 1 else 0

lemma units_eq (y : ℕ) : unitsBelow y y = Nat.totient y := by
  have h : ∀ k, unitsBelow y k = Nat.count (Nat.Coprime y) k := by
    intro k
    induction k with
    | zero => simp [unitsBelow]
    | succ k ih =>
      rw [unitsBelow, ih, Nat.count_succ]
  rw [h, Nat.count_eq_card_filter_range, Nat.totient_eq_card_coprime]

/-- Bit n records a sum n obtained by adding one of f(1), ..., f(k)
to a value represented by a set bit of the input mask. -/
def extend (f : ℕ → ℕ) (mask : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => extend f mask k ||| (mask <<< f (k + 1))

lemma extend_sound {f : ℕ → ℕ} {mask k n : ℕ}
    (h : (extend f mask k).testBit n = true) :
    ∃ i m : ℕ, 0 < i ∧ mask.testBit m = true ∧ f i + m = n := by
  induction k with
  | zero => simp [extend] at h
  | succ k ih =>
    rw [extend, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨k + 1, n - f (k + 1), by omega, h.2, by omega⟩

lemma covered_bit {mask low high n : ℕ}
    (h : (mask ||| (2 ^ low - 1)) % 2 ^ high = 2 ^ high - 1)
    (lo : low ≤ n) (hi : n < high) : mask.testBit n = true := by
  have bit := congrArg (fun b : ℕ => b.testBit n) h
  simpa [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_two_pow_sub_one,
    hi, Nat.not_lt.mpr lo] using bit

-- Indices 1 through 89 cover both signs of the pentagonal variable.
def pentagons : ℕ := extend (fun i => (pent ((i : ℤ) - 45)).toNat) 1 89
def withPowers : ℕ := extend (fun i => (i - 1) ^ 4) pentagons 8
def represented : ℕ := extend (fun y => y * unitsBelow y y) withPowers 41

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
lemma coverage : (represented ||| (2 ^ 1 - 1)) % 2 ^ 3001 = 2 ^ 3001 - 1 := by
  decide +kernel

lemma witness {n : ℕ} (lo : 0 < n) (hi : n ≤ 3000) :
    ∃ x y z, P n x y z := by
  have hb := covered_bit (n := n) coverage (by omega) (by omega)
  unfold represented at hb
  obtain ⟨y, u, hy, hu, ey⟩ := extend_sound hb
  unfold withPowers at hu
  obtain ⟨i, v, _, hv, ex⟩ := extend_sound hu
  unfold pentagons at hv
  obtain ⟨j, w, _, hw, ez⟩ := extend_sound hv
  have hw0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hw
  change y * unitsBelow y y + u = n at ey
  change (i - 1) ^ 4 + v = u at ex
  change (pent ((j : ℤ) - 45)).toNat + w = v at ez
  refine ⟨i - 1, y, (j : ℤ) - 45, hy, ?_⟩
  change ((↑(i - 1 : ℕ) : ℤ) ^ 4 + (Nat.totient (y ^ 2) : ℤ) + pent ((j : ℤ) - 45)) = n
  rw [totient_square hy, ← units_eq, ← Nat.cast_pow]
  have hp := (pent_bounds ((j : ℤ) - 45)).2.2
  omega

end PentagonalSums

theorem OMA.solution : OMA.R_oeis_a262979_R1.H1 := by
  intro n lo hi
  obtain ⟨x, y, z, h⟩ := PentagonalSums.witness lo hi
  exact (Set.ncard_pos (PentagonalSums.finite_representations n)).mpr ⟨(x, y, z), h⟩

