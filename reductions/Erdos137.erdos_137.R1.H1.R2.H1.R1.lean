import OMAReductions.R_Erdos137_erdos_137_R1_H1_R2
import Mathlib

-- Reduction Erdos137.erdos_137.R1.H1.R2.H1.R1 of step Erdos137.erdos_137.R1.H1.R2.H1
-- Credit: @Tim123-pro
-- Bidirectional Pell rank-of-appearance periodicity, X^3 cubing congruence,
-- squarefree-cube * square decomposition, and mod-8 even-center exclusion.

namespace OMA.R_Erdos137_erdos_137_R1_H1_R2_H1_R1

open scoped Classical

/-- Reduced Pell-orbit witness for `Erdos137.erdos_137.R1.H1.R2.H1`: `d ≥ 2` is squarefree,
`u` is fundamental, the orbit coordinate decomposes as `b ^ 3 * t ^ 2` with `Squarefree b` coprime
to `d`, any even orbit coordinate forces `d % 8 = 7` and `4 ∣ u.x.natAbs`, every prime `p` whose
minimal rank of appearance `r` divides `k` with odd quotient `2 * q + 1` satisfies
`p ^ 2 ∣ (2 * q + 1) * (u ^ r).x.natAbs`, and every prime `p ∣ b` satisfies the stronger
cubing condition `p ^ 3 ∣ (2 * q + 1) * (u ^ r).x.natAbs`. -/
def H1 : Prop :=
  ∃ (d : ℕ) (u : Pell.Solution₁ (d : ℤ)) (j k b t : ℕ),
    k = (d / Nat.gcd d u.y.natAbs) * (j + 1) ∧
    2 ≤ d ∧ Squarefree d ∧ Pell.IsFundamental u ∧
    1 ≤ b ∧ 1 ≤ t ∧ Squarefree b ∧ Nat.Coprime b d ∧
    (2 ∣ u.x.natAbs ∧ k % 2 = 1 → d % 8 = 7 ∧ 4 ∣ u.x.natAbs) ∧
    (∀ p : ℕ, p.Prime → ∀ r q : ℕ, 0 < r →
      p ∣ (u ^ r).x.natAbs →
      (∀ r' : ℕ, 0 < r' → r' < r → ¬ p ∣ (u ^ r').x.natAbs) →
      k = r * (2 * q + 1) →
      p ^ 2 ∣ (2 * q + 1) * (u ^ r).x.natAbs) ∧
    (∀ p : ℕ, p.Prime → p ∣ b →
      ∃ r q : ℕ, 0 < r ∧
        p ∣ (u ^ r).x.natAbs ∧
        (∀ r' : ℕ, 0 < r' → r' < r → ¬ p ∣ (u ^ r').x.natAbs) ∧
        k = r * (2 * q + 1) ∧
        p ^ 3 ∣ (2 * q + 1) * (u ^ r).x.natAbs)

/-- Unconditional Pell `x`-coordinate cubing congruence and minimal rank-of-appearance
periodicity on `Pell.Solution₁ (d : ℤ)`. -/
def H2 : Prop :=
  ∀ (d : ℕ) (u : Pell.Solution₁ (d : ℤ)),
    (∀ v : Pell.Solution₁ (d : ℤ), ∀ q : ℕ,
      v.x ^ 3 ∣ (v ^ (2 * q + 1)).x - (-1 : ℤ) ^ q * (2 * (q : ℤ) + 1) * v.x) ∧
    (∀ p : ℕ, p.Prime → ∀ r : ℕ, 0 < r → p ∣ (u ^ r).x.natAbs →
      (∀ r' : ℕ, 0 < r' → r' < r → ¬ p ∣ (u ^ r').x.natAbs) →
      ∀ k : ℕ, p ∣ (u ^ k).x.natAbs ↔ ∃ q : ℕ, k = r * (2 * q + 1))

lemma int_natCast_dvd_iff_natAbs (m : ℕ) (z : ℤ) : (m : ℤ) ∣ z ↔ m ∣ z.natAbs := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]

lemma int_sq_eq_natAbs_sq (z : ℤ) : z ^ 2 = (z.natAbs : ℤ) ^ 2 := by
  rcases Int.natAbs_eq z with h | h
  · nth_rw 1 [h]
  · nth_rw 1 [h]; ring

lemma powerful_iff_prime_sq {N : ℕ} (hN : N ≠ 0) :
    N.Powerful ↔ ∀ p : ℕ, p.Prime → p ∣ N → p ^ 2 ∣ N := by
  dsimp [Nat.Powerful, Nat.Full]
  constructor
  · intro h p hp hdvd
    exact h p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hN⟩)
  · intro h p hp
    obtain ⟨hpp, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    exact h p hpp hdvd

/-- Given the cubing congruence of `H2`, if `p ∣ v.x.natAbs` and `e ≤ 3`, then `p ^ e` divides
`(v ^ (2 * q + 1)).x.natAbs` iff `p ^ e` divides `(2 * q + 1) * v.x.natAbs`. -/
lemma pell_pow_x_dvd_iff {d : ℤ} {v : Pell.Solution₁ d} {p e q : ℕ}
    (he : e ≤ 3) (hpv : p ∣ v.x.natAbs)
    (hcub : v.x ^ 3 ∣ (v ^ (2 * q + 1)).x - (-1 : ℤ) ^ q * (2 * (q : ℤ) + 1) * v.x) :
    p ^ e ∣ (v ^ (2 * q + 1)).x.natAbs ↔ p ^ e ∣ (2 * q + 1) * v.x.natAbs := by
  have hpvz : (p : ℤ) ∣ v.x := (int_natCast_dvd_iff_natAbs p v.x).mpr hpv
  have hpe_v3 : ((p ^ e : ℕ) : ℤ) ∣ v.x ^ 3 := by
    rw [Nat.cast_pow]
    exact dvd_trans (pow_dvd_pow (p : ℤ) he) (pow_dvd_pow_of_dvd hpvz 3)
  have hdiff : ((p ^ e : ℕ) : ℤ) ∣
      (v ^ (2 * q + 1)).x - (-1 : ℤ) ^ q * (2 * (q : ℤ) + 1) * v.x :=
    dvd_trans hpe_v3 hcub
  have hrhs_abs : ((-1 : ℤ) ^ q * (2 * (q : ℤ) + 1) * v.x).natAbs =
      (2 * q + 1) * v.x.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
    have h2q : (2 * (q : ℤ) + 1).natAbs = 2 * q + 1 := by
      have hcast : ((2 * q + 1 : ℕ) : ℤ) = 2 * (q : ℤ) + 1 := by push_cast; ring
      rw [← hcast, Int.natAbs_natCast]
    rw [show (-1 : ℤ).natAbs = 1 from rfl, one_pow, one_mul, h2q]
  rw [← int_natCast_dvd_iff_natAbs (p ^ e) (v ^ (2 * q + 1)).x,
      ← hrhs_abs, ← int_natCast_dvd_iff_natAbs (p ^ e)]
  constructor
  · intro hl
    have hsub := dvd_sub hl hdiff
    simpa only [sub_sub_cancel] using hsub
  · intro hr
    have hadd := dvd_add hdiff hr
    simpa only [sub_add_cancel] using hadd

/-- Every squarefree `b` whose prime factors all divide `s` divides `s`. -/
lemma dvd_of_squarefree_of_prime_dvd (b : ℕ) :
    ∀ (s : ℕ), Squarefree b → (∀ p : ℕ, p.Prime → p ∣ b → p ∣ s) → b ∣ s := by
  refine Nat.strong_induction_on b ?_
  intro b ih s hb_sf hps
  rcases eq_or_ne b 0 with rfl | hb0
  · exfalso
    exact not_isUnit_zero (hb_sf 0 (by simp))
  rcases eq_or_ne b 1 with rfl | hb1
  · exact one_dvd s
  · let p := b.minFac
    have hp : p.Prime := Nat.minFac_prime hb1
    have hpb : p ∣ b := Nat.minFac_dvd b
    have hps_p : p ∣ s := hps p hp hpb
    obtain ⟨b', hb'_eq⟩ := hpb
    obtain ⟨s', hs'_eq⟩ := hps_p
    have hp_pos : 0 < p := hp.pos
    have hb'_pos : 0 < b' := by
      by_contra hle
      have hb'0 : b' = 0 := by omega
      rw [hb'0, mul_zero] at hb'_eq
      exact hb0 hb'_eq
    have hb'_lt : b' < b := by
      have h1p : 1 < p := hp.one_lt
      calc b' = 1 * b' := (one_mul b').symm
        _ < p * b' := Nat.mul_lt_mul_of_pos_right h1p hb'_pos
        _ = b := hb'_eq.symm
    have hb'_dvd_b : b' ∣ b := ⟨p, by rw [hb'_eq, mul_comm]⟩
    have hb'_sf : Squarefree b' := fun r hr => hb_sf r (dvd_trans hr hb'_dvd_b)
    have hnp_b' : ¬ p ∣ b' := by
      intro hpb'
      have hpp_b : p * p ∣ b := by
        rw [hb'_eq]
        exact mul_dvd_mul_left p hpb'
      exact hp.ne_one (Nat.isUnit_iff.mp (hb_sf p hpp_b))
    have hps' : ∀ q : ℕ, q.Prime → q ∣ b' → q ∣ s' := by
      intro q hq hqb'
      have hqs : q ∣ p * s' := hs'_eq ▸ hps q hq (dvd_trans hqb' hb'_dvd_b)
      rcases hq.dvd_mul.mp hqs with hqp | hqs'
      · exfalso
        have hq_eq_p : q = p := ((hp.dvd_iff_eq hq.ne_one).mp hqp).symm
        exact hnp_b' (hq_eq_p ▸ hqb')
      · exact hqs'
    have hb's' : b' ∣ s' := ih b' hb'_lt s' hb'_sf hps'
    rw [hb'_eq, hs'_eq]
    exact mul_dvd_mul_left p hb's'

/-- Every nonzero powerful integer decomposes as `b ^ 3 * t ^ 2` with `Squarefree b`, `1 ≤ b`, `1 ≤ t`. -/
lemma powerful_cube_mul_sq {m : ℕ} (hm0 : m ≠ 0) (hP : m.Powerful) :
    ∃ b t : ℕ, 1 ≤ b ∧ 1 ≤ t ∧ Squarefree b ∧ m = b ^ 3 * t ^ 2 := by
  obtain ⟨b, s, hsb, hb_sf⟩ := Nat.sq_mul_squarefree m
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hsb
    exact hm0 hsb.symm
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hsb
    exact hm0 hsb.symm
  have hbs : b ∣ s := by
    refine dvd_of_squarefree_of_prime_dvd b s hb_sf ?_
    intro p hp hpb
    by_contra hnps
    have hpm : p ∣ m := hsb ▸ dvd_mul_of_dvd_right hpb (s ^ 2)
    have hp2m : p ^ 2 ∣ s ^ 2 * b := hsb.symm ▸ (powerful_iff_prime_sq hm0).mp hP p hp hpm
    have hcop : (p ^ 2).Coprime (s ^ 2) :=
      ((hp.coprime_iff_not_dvd.mpr hnps).pow_right 2).pow_left 2
    have hp2b : p ^ 2 ∣ b := hcop.dvd_of_dvd_mul_left hp2m
    rw [sq] at hp2b
    exact hp.ne_one (Nat.isUnit_iff.mp (hb_sf p hp2b))
  obtain ⟨t, rfl⟩ := hbs
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hs0
    exact hs0 rfl
  refine ⟨b, t, by omega, by omega, hb_sf, ?_⟩
  rw [← hsb]
  ring

/-- If `u : Pell.Solution₁ (d : ℤ)` has `4 ∣ u.x.natAbs`, then `d % 8 = 7`. -/
lemma mod_eight_of_four_dvd_x {d : ℕ} (u : Pell.Solution₁ (d : ℤ))
    (h4 : 4 ∣ u.x.natAbs) : d % 8 = 7 := by
  have hprop_z : (u.x.natAbs : ℤ) ^ 2 = 1 + (d : ℤ) * (u.y.natAbs : ℤ) ^ 2 := by
    rw [← int_sq_eq_natAbs_sq u.x, ← int_sq_eq_natAbs_sq u.y]
    exact u.prop_x
  have hprop : u.x.natAbs ^ 2 = 1 + d * u.y.natAbs ^ 2 := by exact_mod_cast hprop_z
  obtain ⟨w, hw⟩ := h4
  have h8 : (1 + d * (u.y.natAbs * u.y.natAbs)) % 8 = 0 := by
    rw [← sq, ← hprop, hw]
    have h16 : (4 * w) ^ 2 = 8 * (2 * w ^ 2) := by ring
    rw [h16]
    omega
  have hy_mod : (u.y.natAbs * u.y.natAbs) % 8 =
      ((u.y.natAbs % 8) * (u.y.natAbs % 8)) % 8 := Nat.mul_mod _ _ 8
  have hsum_mod : (1 + (d % 8) * ((u.y.natAbs * u.y.natAbs) % 8)) % 8 = 0 := by
    rw [Nat.add_mod, Nat.mul_mod d] at h8
    simpa [Nat.add_mod, Nat.mul_mod] using h8
  rw [hy_mod] at hsum_mod
  have hy_cases : u.y.natAbs % 8 = 0 ∨ u.y.natAbs % 8 = 1 ∨ u.y.natAbs % 8 = 2 ∨
      u.y.natAbs % 8 = 3 ∨ u.y.natAbs % 8 = 4 ∨ u.y.natAbs % 8 = 5 ∨
      u.y.natAbs % 8 = 6 ∨ u.y.natAbs % 8 = 7 := by omega
  rcases hy_cases with hy | hy | hy | hy | hy | hy | hy | hy <;>
    rw [hy] at hsum_mod <;> omega

theorem main : H1 → H2 → OMA.R_Erdos137_erdos_137_R1_H1_R2.H1 := by
  rintro ⟨d, u, j, k, -, -, hk_eq, -, hd_sf, hu, -, -, -, -, -, hloc_p2, -⟩ h2
  obtain ⟨hcub, hper⟩ := h2 d u
  refine ⟨d, u, j, hd_sf, hu, ?_⟩
  rw [← hk_eq]
  have hxk_pos : 0 < (u ^ k).x := Pell.Solution₁.x_pow_pos hu.x_pos k
  have hxk_nz : (u ^ k).x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (ne_of_gt hxk_pos)
  rw [powerful_iff_prime_sq hxk_nz]
  intro p hp hpk
  have hex_r : ∃ r' : ℕ, p ∣ (u ^ r').x.natAbs := ⟨k, hpk⟩
  let r := Nat.find hex_r
  have hr_dvd : p ∣ (u ^ r).x.natAbs := Nat.find_spec hex_r
  have hr_pos : 0 < r := by
    by_contra hle
    have hr0 : r = 0 := by omega
    have hp1 : p ∣ (u ^ 0).x.natAbs := hr0 ▸ hr_dvd
    rw [pow_zero, Pell.Solution₁.x_one] at hp1
    exact hp.ne_one (Nat.dvd_one.mp hp1)
  have hr_min : ∀ r' : ℕ, 0 < r' → r' < r → ¬ p ∣ (u ^ r').x.natAbs :=
    fun r' _ hlt => Nat.find_min hex_r hlt
  obtain ⟨q, hkq⟩ := (hper p hp r hr_pos hr_dvd hr_min k).mp hpk
  have hp2_lin : p ^ 2 ∣ (2 * q + 1) * (u ^ r).x.natAbs :=
    hloc_p2 p hp r q hr_pos hr_dvd hr_min hkq
  have hp2_pow : p ^ 2 ∣ ((u ^ r) ^ (2 * q + 1)).x.natAbs :=
    (pell_pow_x_dvd_iff (by decide : 2 ≤ 3) hr_dvd (hcub (u ^ r) q)).mpr hp2_lin
  rwa [← pow_mul, ← hkq] at hp2_pow

/-- Completeness of `H1` modulo `H2`: any witness to `Erdos137.erdos_137.R1.H1.R2.H1` satisfies
all rank-of-appearance, cubing, decomposition, coprimality, and mod-8 parity constraints of `H1`. -/
theorem converse (h2 : H2) : OMA.R_Erdos137_erdos_137_R1_H1_R2.H1 → H1 := by
  rintro ⟨d, u, j, hd_sf, hu, hP⟩
  let k := (d / Nat.gcd d u.y.natAbs) * (j + 1)
  have hd_pos_z : 0 < (d : ℤ) := hu.d_pos
  have hd_pos : 0 < d := by exact_mod_cast hd_pos_z
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by omega
    subst hd1
    exact hu.d_nonsquare ⟨1, by norm_num⟩
  have hxk_pos : 0 < (u ^ k).x := Pell.Solution₁.x_pow_pos hu.x_pos k
  have hxk_nz : (u ^ k).x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (ne_of_gt hxk_pos)
  obtain ⟨b, t, hb1, ht1, hb_sf, hm_eq⟩ := powerful_cube_mul_sq hxk_nz hP
  have hcop_bd : Nat.Coprime b d := by
    let g := Nat.gcd b d
    have hgb : g ∣ b := Nat.gcd_dvd_left b d
    have hgd : g ∣ d := Nat.gcd_dvd_right b d
    have hgm : g ∣ (u ^ k).x.natAbs := by
      rw [hm_eq, pow_succ' b 2]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hgb _) _
    have hgm2 : g ∣ (u ^ k).x.natAbs ^ 2 := by
      rw [sq]
      exact dvd_mul_of_dvd_left hgm _
    have hprop_z : ((u ^ k).x.natAbs : ℤ) ^ 2 = 1 + (d : ℤ) * ((u ^ k).y.natAbs : ℤ) ^ 2 := by
      rw [← int_sq_eq_natAbs_sq (u ^ k).x, ← int_sq_eq_natAbs_sq (u ^ k).y]
      exact (u ^ k).prop_x
    have hprop : (u ^ k).x.natAbs ^ 2 = d * (u ^ k).y.natAbs ^ 2 + 1 := by
      have h : (u ^ k).x.natAbs ^ 2 = 1 + d * (u ^ k).y.natAbs ^ 2 := by exact_mod_cast hprop_z
      omega
    rw [hprop] at hgm2
    have hg1 : g ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_left hgd _)).mp hgm2
    exact Nat.dvd_one.mp hg1
  obtain ⟨hcub, hper⟩ := h2 d u
  have hloc_p2 : ∀ p : ℕ, p.Prime → ∀ r q : ℕ, 0 < r →
      p ∣ (u ^ r).x.natAbs →
      (∀ r' : ℕ, 0 < r' → r' < r → ¬ p ∣ (u ^ r').x.natAbs) →
      k = r * (2 * q + 1) →
      p ^ 2 ∣ (2 * q + 1) * (u ^ r).x.natAbs := by
    intro p hp r q hr_pos hr_dvd hr_min hkq
    have hpk : p ∣ (u ^ k).x.natAbs :=
      (hper p hp r hr_pos hr_dvd hr_min k).mpr ⟨q, hkq⟩
    have hp2k : p ^ 2 ∣ (u ^ k).x.natAbs :=
      (powerful_iff_prime_sq hxk_nz).mp hP p hp hpk
    rw [hkq, pow_mul] at hp2k
    exact (pell_pow_x_dvd_iff (by decide : 2 ≤ 3) hr_dvd (hcub (u ^ r) q)).mp hp2k
  have heven : 2 ∣ u.x.natAbs ∧ k % 2 = 1 → d % 8 = 7 ∧ 4 ∣ u.x.natAbs := by
    rintro ⟨h2ux, hk_odd⟩
    let q := k / 2
    have hkq : k = 1 * (2 * q + 1) := by dsimp [q]; omega
    have hr1_dvd : 2 ∣ (u ^ 1).x.natAbs := by simpa only [pow_one] using h2ux
    have hr1_min : ∀ r' : ℕ, 0 < r' → r' < 1 → ¬ 2 ∣ (u ^ r').x.natAbs := by
      intro r' hr0 hr1; omega
    have h4_mul : 2 ^ 2 ∣ (2 * q + 1) * (u ^ 1).x.natAbs :=
      hloc_p2 2 Nat.prime_two 1 q (by decide) hr1_dvd hr1_min hkq
    rw [pow_one] at h4_mul
    have hcop4 : (2 ^ 2).Coprime (2 * q + 1) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left 2
    have h4ux : 4 ∣ u.x.natAbs := hcop4.dvd_of_dvd_mul_left h4_mul
    exact ⟨mod_eight_of_four_dvd_x u h4ux, h4ux⟩
  have hloc_p3 : ∀ p : ℕ, p.Prime → p ∣ b →
      ∃ r q : ℕ, 0 < r ∧
        p ∣ (u ^ r).x.natAbs ∧
        (∀ r' : ℕ, 0 < r' → r' < r → ¬ p ∣ (u ^ r').x.natAbs) ∧
        k = r * (2 * q + 1) ∧
        p ^ 3 ∣ (2 * q + 1) * (u ^ r).x.natAbs := by
    intro p hp hpb
    have hp3k : p ^ 3 ∣ (u ^ k).x.natAbs := by
      rw [hm_eq]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpb 3) _
    have hpk : p ∣ (u ^ k).x.natAbs :=
      dvd_trans (by simpa only [pow_one] using pow_dvd_pow p (by decide : 1 ≤ 3)) hp3k
    have hex_r : ∃ r' : ℕ, p ∣ (u ^ r').x.natAbs := ⟨k, hpk⟩
    let r := Nat.find hex_r
    have hr_dvd : p ∣ (u ^ r).x.natAbs := Nat.find_spec hex_r
    have hr_pos : 0 < r := by
      by_contra hle
      have hr0 : r = 0 := by omega
      have hp1 : p ∣ (u ^ 0).x.natAbs := hr0 ▸ hr_dvd
      rw [pow_zero, Pell.Solution₁.x_one] at hp1
      exact hp.ne_one (Nat.dvd_one.mp hp1)
    have hr_min : ∀ r' : ℕ, 0 < r' → r' < r → ¬ p ∣ (u ^ r').x.natAbs :=
      fun r' _ hlt => Nat.find_min hex_r hlt
    obtain ⟨q, hkq⟩ := (hper p hp r hr_pos hr_dvd hr_min k).mp hpk
    rw [hkq, pow_mul] at hp3k
    have hp3_lin : p ^ 3 ∣ (2 * q + 1) * (u ^ r).x.natAbs :=
      (pell_pow_x_dvd_iff (le_refl 3) hr_dvd (hcub (u ^ r) q)).mp hp3k
    exact ⟨r, q, hr_pos, hr_dvd, hr_min, hkq, hp3_lin⟩
  exact ⟨d, u, j, k, b, t, rfl, hd2, hd_sf, hu, hb1, ht1, hb_sf, hcop_bd,
    heven, hloc_p2, hloc_p3⟩

end OMA.R_Erdos137_erdos_137_R1_H1_R2_H1_R1
