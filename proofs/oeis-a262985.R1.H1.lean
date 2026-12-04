import OMAReductions.R_oeis_a262985_R1

-- Step oeis-a262985.R1.H1: hypothesis H1 of reduction oeis-a262985.R1
-- Credit: @IQBoostPlus

namespace TotientSums

open OMA.S_oeis_a262985

lemma totient_square {y : ℕ} (hy : 0 < y) :
    Nat.totient (y ^ 2) = y * Nat.totient y := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hy)
  have h := Nat.totient_gcd_mul_totient_mul y y
  rw [Nat.gcd_self] at h
  simpa only [pow_two, mul_assoc, mul_left_comm, mul_comm] using h

lemma finite_representations (n : ℕ) :
    {t : ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2}.Finite := by
  apply ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Iic n))).subset
  rintro ⟨x, y, z⟩ ⟨hx, hy, hz, heq⟩
  change 0 < y at hy
  change 0 < z at hz
  change 2 ^ x + Nat.totient (y ^ 2) + z * (z + 1) / 2 = n at heq
  rw [totient_square hy] at heq
  have bx := Nat.lt_two_pow_self (n := x)
  have by' : y ≤ y * Nat.totient y :=
    Nat.le_mul_of_pos_right y (Nat.totient_pos.mpr hy)
  have bz : 2 * z ≤ z * (z + 1) := by nlinarith
  exact ⟨show x ≤ n by omega, show y ≤ n by omega, show z ≤ n by omega⟩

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

def triangles : ℕ := extend (fun z => z * (z + 1) / 2) 1 140
def withPowers : ℕ := extend (fun x => 2 ^ x) triangles 13
def represented : ℕ := extend (fun y => y * unitsBelow y y) withPowers 74

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
lemma coverage : (represented ||| (2 ^ 4 - 1)) % 2 ^ 10001 = 2 ^ 10001 - 1 := by
  decide +kernel

lemma witness {n : ℕ} (lo : 3 < n) (hi : n ≤ 10000) :
    ∃ x y z, P n x y z := by
  have hb := covered_bit (n := n) coverage (by omega) (by omega)
  unfold represented at hb
  obtain ⟨y, u, hy, hu, ey⟩ := extend_sound hb
  unfold withPowers at hu
  obtain ⟨x, v, hx, hv, ex⟩ := extend_sound hu
  unfold triangles at hv
  obtain ⟨z, w, hz, hw, ez⟩ := extend_sound hv
  have hw0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hw
  change y * unitsBelow y y + u = n at ey
  change 2 ^ x + v = u at ex
  change z * (z + 1) / 2 + w = v at ez
  refine ⟨x, y, z, hx, hy, hz, ?_⟩
  rw [totient_square hy, ← units_eq]
  omega

end TotientSums

theorem OMA.solution : OMA.R_oeis_a262985_R1.H1 := by
  intro n lo hi
  obtain ⟨x, y, z, h⟩ := TotientSums.witness lo hi
  exact (Set.ncard_pos (TotientSums.finite_representations n)).mpr ⟨(x, y, z), h⟩

