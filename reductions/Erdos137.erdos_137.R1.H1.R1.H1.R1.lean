import OMAReductions.R_Erdos137_erdos_137_R1_H1_R1
import Mathlib

-- Reduction Erdos137.erdos_137.R1.H1.R1.H1.R1 of step Erdos137.erdos_137.R1.H1.R1.H1
-- Credit: @Tim123-pro
-- Collapses all three width-3 parity disjuncts into the unified Catalan-Mollin-Walsh center
-- system m = a + 1 >= 27, m % 4 != 2, m % 9 in {0, 1, 8}, m = u^2 * v^3, m^2 - 1 = w^2 * z^3.

namespace OMA.R_Erdos137_erdos_137_R1_H1_R1_H1_R1

/-- Unified Catalan–Mollin–Walsh center witness (`m = a + 1`) collapsing all three parity
disjuncts of `Erdos137.erdos_137.R1.H1.R1.H1`: `27 ≤ m`, `m % 4 ≠ 2`,
`m % 9 = 0 ∨ m % 9 = 1 ∨ m % 9 = 8` (eliminating 27 of 36 residue classes modulo 36), and
coprime canonical squarefree-cube representations `m = u ^ 2 * v ^ 3` and
`m ^ 2 - 1 = w ^ 2 * z ^ 3`. -/
def H1 : Prop :=
  ∃ m u v w z : ℕ,
    27 ≤ m ∧
    m % 4 ≠ 2 ∧
    (m % 9 = 0 ∨ m % 9 = 1 ∨ m % 9 = 8) ∧
    0 < u ∧ 0 < v ∧ Squarefree v ∧ m = u ^ 2 * v ^ 3 ∧
    0 < w ∧ 0 < z ∧ Squarefree z ∧ m ^ 2 - 1 = w ^ 2 * z ^ 3 ∧
    Nat.Coprime v z

/-- Golomb's canonical squarefree-cube characterization of positive powerful numbers. -/
def H2 : Prop :=
  ∀ M : ℕ, 0 < M →
    (M.Powerful ↔ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Squarefree v ∧ M = u ^ 2 * v ^ 3)

lemma powerful_iff_prime_sq {N : ℕ} (hN : N ≠ 0) :
    N.Powerful ↔ ∀ p : ℕ, p.Prime → p ∣ N → p ^ 2 ∣ N := by
  dsimp [Nat.Powerful, Nat.Full]
  constructor
  · intro h p hp hdvd
    exact h p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hN⟩)
  · intro h p hp
    obtain ⟨hpp, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    exact h p hpp hdvd

lemma powerful_mul {A B : ℕ} (hA0 : A ≠ 0) (hB0 : B ≠ 0)
    (hA : A.Powerful) (hB : B.Powerful) : (A * B).Powerful := by
  rw [powerful_iff_prime_sq (mul_ne_zero hA0 hB0)]
  intro p hp hpAB
  rcases hp.prime.dvd_mul.mp hpAB with hpA | hpB
  · exact dvd_mul_of_dvd_left ((powerful_iff_prime_sq hA0).mp hA p hp hpA) B
  · exact dvd_mul_of_dvd_right ((powerful_iff_prime_sq hB0).mp hB p hp hpB) A

lemma two_mul_powerful_of_four_dvd {A : ℕ} (hA0 : A ≠ 0) (h4 : 4 ∣ A) (hA : A.Powerful) :
    (2 * A).Powerful := by
  rw [powerful_iff_prime_sq (by omega)]
  intro p hp hp2A
  rcases eq_or_ne p 2 with rfl | hp2
  · show 4 ∣ 2 * A
    exact dvd_mul_of_dvd_right h4 2
  · have hpA : p ∣ A := (hp.prime.dvd_mul.mp hp2A).resolve_left fun h => by
      have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) h
      have hge2 : 2 ≤ p := hp.two_le
      omega
    exact dvd_mul_of_dvd_right ((powerful_iff_prime_sq hA0).mp hA p hp hpA) 2

lemma odd_prime_coprime_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : p.Coprime 2 :=
  hp.coprime_iff_not_dvd.mpr fun h =>
    hp2 (Or.resolve_left (Nat.dvd_prime Nat.prime_two |>.mp h) hp.ne_one)

lemma even_four_dvd_half_powerful {u q : ℕ} (hu0 : 0 < u) (hq0 : 0 < q)
    (h4u : 4 ∣ u) (hq_odd : q % 2 = 1) (hcop : Nat.Coprime u q)
    (hprod : (u * (2 * q)).Powerful) : u.Powerful ∧ q.Powerful := by
  have hprod_nz : u * (2 * q) ≠ 0 := by positivity
  have hpow := (powerful_iff_prime_sq hprod_nz).mp hprod
  constructor
  · rw [powerful_iff_prime_sq (by omega)]
    intro p hp hpu
    rcases eq_or_ne p 2 with rfl | hp2
    · exact h4u
    · have hp_prod : p ∣ u * (2 * q) := dvd_mul_of_dvd_left hpu (2 * q)
      have hp2_prod : p ^ 2 ∣ u * (2 * q) := hpow p hp hp_prod
      have hcop_2q : p.Coprime (2 * q) :=
        (odd_prime_coprime_two hp hp2).mul_right (hcop.coprime_dvd_left hpu)
      exact (hcop_2q.pow_left 2).dvd_of_dvd_mul_right hp2_prod
  · rw [powerful_iff_prime_sq (by omega)]
    intro p hp hpq
    have hp2 : p ≠ 2 := by rintro rfl; omega
    have hp_prod : p ∣ u * (2 * q) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hpq 2) u
    have hp2_prod : p ^ 2 ∣ (2 * u) * q := by
      have h1 := hpow p hp hp_prod
      have heq : u * (2 * q) = (2 * u) * q := by ring
      rwa [heq] at h1
    have hcop_2u : p.Coprime (2 * u) :=
      (odd_prime_coprime_two hp hp2).mul_right (hcop.symm.coprime_dvd_left hpq)
    exact (hcop_2u.pow_left 2).dvd_of_dvd_mul_left hp2_prod

theorem main : H1 → H2 → OMA.R_Erdos137_erdos_137_R1_H1_R1.H1 := by
  rintro ⟨m, u, v, w, z, hm27, _, _, hu, hv, hvsf, hm_eq, hw, hz, hzsf, hm2_eq, _⟩ h2
  let a := m - 1
  have ha0 : 0 < a := by omega
  have hm_a : m = a + 1 := by omega
  have hm_pos : 0 < m := by omega
  have hm2_eq_prod : m ^ 2 - 1 = a * (a + 2) := by
    rw [hm_a]
    have hring : (a + 1) ^ 2 = a * (a + 2) + 1 := by ring
    omega
  have hm2_pos : 0 < m ^ 2 - 1 := by rw [hm2_eq_prod]; positivity
  have hm_pow : m.Powerful := (h2 m hm_pos).mpr ⟨u, v, hu, hv, hvsf, hm_eq⟩
  have hprod_pow : (a * (a + 2)).Powerful := by
    rw [← hm2_eq_prod]
    exact (h2 (m ^ 2 - 1) hm2_pos).mpr ⟨w, z, hw, hz, hzsf, hm2_eq⟩
  have ha1_pow : (a + 1).Powerful := hm_a ▸ hm_pow
  refine ⟨a, ha0, ?_⟩
  rcases (by omega : a % 2 = 1 ∨ a % 2 = 0) with ha_odd | ha_even
  · left
    have hcop : Nat.Coprime a (a + 2) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      let p := (Nat.gcd a (a + 2)).minFac
      have hp : p.Prime := Nat.minFac_prime hne
      have hpa : p ∣ a := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left a (a + 2))
      have hpa2 : p ∣ a + 2 := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right a (a + 2))
      have hp2 : p ∣ 2 := (Nat.dvd_add_right hpa).mp hpa2
      have hp_eq2 : p = 2 := le_antisymm (Nat.le_of_dvd (by decide) hp2) hp.two_le
      rw [hp_eq2] at hpa
      omega
    have hpow_p := (powerful_iff_prime_sq (by positivity)).mp hprod_pow
    have ha_pow : a.Powerful := by
      rw [powerful_iff_prime_sq (by omega)]
      intro p hp hpa
      have hp2_prod := hpow_p p hp (dvd_mul_of_dvd_left hpa (a + 2))
      exact ((hcop.coprime_dvd_left hpa).pow_left 2).dvd_of_dvd_mul_right hp2_prod
    have ha2_pow : (a + 2).Powerful := by
      rw [powerful_iff_prime_sq (by omega)]
      intro p hp hpa2
      have hp2_prod := hpow_p p hp (dvd_mul_of_dvd_right hpa2 a)
      exact ((hcop.symm.coprime_dvd_left hpa2).pow_left 2).dvd_of_dvd_mul_left hp2_prod
    exact ⟨ha_pow, ha1_pow, ha2_pow⟩
  · right
    rcases (by omega : 4 ∣ a ∨ 4 ∣ a + 2) with h4a | h4a2
    · left
      let q := (a + 2) / 2
      have hq_eq : a + 2 = 2 * q := by omega
      have hq0 : 0 < q := by omega
      have hq_odd : q % 2 = 1 := by omega
      have hcop : Nat.Coprime a q := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        let p := (Nat.gcd a q).minFac
        have hp : p.Prime := Nat.minFac_prime hne
        have hpa : p ∣ a := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left a q)
        have hpq : p ∣ q := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right a q)
        have hpa2 : p ∣ a + 2 := hq_eq ▸ dvd_mul_of_dvd_right hpq 2
        have hp2 : p ∣ 2 := (Nat.dvd_add_right hpa).mp hpa2
        have hp_eq2 : p = 2 := le_antisymm (Nat.le_of_dvd (by decide) hp2) hp.two_le
        rw [hp_eq2] at hpq
        omega
      have hprod' : (a * (2 * q)).Powerful := hq_eq ▸ hprod_pow
      obtain ⟨ha_pow, hq_pow⟩ := even_four_dvd_half_powerful ha0 hq0 h4a hq_odd hcop hprod'
      exact ⟨h4a, ha_pow, ha1_pow, hq_pow⟩
    · right
      let q := a / 2
      have hq_eq : a = 2 * q := by omega
      have hq0 : 0 < q := by omega
      have hq_odd : q % 2 = 1 := by omega
      have hcop : Nat.Coprime (a + 2) q := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        let p := (Nat.gcd (a + 2) q).minFac
        have hp : p.Prime := Nat.minFac_prime hne
        have hpa2 : p ∣ a + 2 := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left (a + 2) q)
        have hpq : p ∣ q := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right (a + 2) q)
        have hpa : p ∣ a := hq_eq ▸ dvd_mul_of_dvd_right hpq 2
        have hp2 : p ∣ 2 := (Nat.dvd_add_right hpa).mp hpa2
        have hp_eq2 : p = 2 := le_antisymm (Nat.le_of_dvd (by decide) hp2) hp.two_le
        rw [hp_eq2] at hpq
        omega
      have hprod' : ((a + 2) * (2 * q)).Powerful := by
        have heq : a * (a + 2) = (a + 2) * (2 * q) := by
          nth_rw 1 [hq_eq]
          ring
        rwa [heq] at hprod_pow
      obtain ⟨ha2_pow, hq_pow⟩ :=
        even_four_dvd_half_powerful (by omega) hq0 h4a2 hq_odd hcop hprod'
      exact ⟨h4a2, hq_pow, ha1_pow, ha2_pow⟩

/-- Exact equivalence direction (`converse`): every witness of `Erdos137.erdos_137.R1.H1.R1.H1`
yields a reduced Catalan–Mollin–Walsh witness of `H1`. -/
theorem converse (h2 : H2) : OMA.R_Erdos137_erdos_137_R1_H1_R1.H1 → H1 := by
  rintro ⟨a, ha0, hcases⟩
  let m := a + 1
  have hm_ge2 : 2 ≤ m := by omega
  have hm_pos : 0 < m := by omega
  have hm2_eq_prod : m ^ 2 - 1 = a * (a + 2) := by
    have hring : (a + 1) ^ 2 = a * (a + 2) + 1 := by ring
    dsimp [m]; omega
  have hm2_pos : 0 < m ^ 2 - 1 := by rw [hm2_eq_prod]; positivity
  have hboth : m.Powerful ∧ (m ^ 2 - 1).Powerful := by
    rcases hcases with ⟨ha_p, ha1_p, ha2_p⟩ | ⟨h4a, ha_p, ha1_p, hhalf_p⟩ | ⟨h4a2, hhalf_p, ha1_p, ha2_p⟩
    · refine ⟨ha1_p, ?_⟩
      rw [hm2_eq_prod]
      exact powerful_mul (by omega) (by omega) ha_p ha2_p
    · refine ⟨ha1_p, ?_⟩
      have h2a_p : (2 * a).Powerful := two_mul_powerful_of_four_dvd (by omega) h4a ha_p
      have hprod_eq : m ^ 2 - 1 = (2 * a) * ((a + 2) / 2) := by
        rw [hm2_eq_prod]
        have heven : a + 2 = 2 * ((a + 2) / 2) := by omega
        nth_rw 1 [heven]
        ring
      rw [hprod_eq]
      exact powerful_mul (by omega) (by omega) h2a_p hhalf_p
    · refine ⟨ha1_p, ?_⟩
      have h2a2_p : (2 * (a + 2)).Powerful := two_mul_powerful_of_four_dvd (by omega) h4a2 ha2_p
      have hprod_eq : m ^ 2 - 1 = (a / 2) * (2 * (a + 2)) := by
        rw [hm2_eq_prod]
        have heven : a = 2 * (a / 2) := by omega
        nth_rw 1 [heven]
        ring
      rw [hprod_eq]
      exact powerful_mul (by omega) (by omega) hhalf_p h2a2_p
  obtain ⟨hm_pow, hm2_pow⟩ := hboth
  have hm_mod4 : m % 4 ≠ 2 := by
    intro hmod4
    have h2m : 2 ∣ m := ⟨m / 2, by omega⟩
    have h4m : 4 ∣ m := (powerful_iff_prime_sq (by omega)).mp hm_pow 2 Nat.prime_two h2m
    omega
  have hm_mod9 : m % 9 = 0 ∨ m % 9 = 1 ∨ m % 9 = 8 := by
    by_cases h3m : 3 ∣ m
    · have h9m : 9 ∣ m := (powerful_iff_prime_sq (by omega)).mp hm_pow 3 Nat.prime_three h3m
      exact Or.inl (by omega)
    · have h3m2 : 3 ∣ m ^ 2 - 1 := by
        rw [hm2_eq_prod]
        have h3cases : a % 3 = 0 ∨ (a + 2) % 3 = 0 := by dsimp [m] at h3m; omega
        rcases h3cases with h0 | h20
        · exact dvd_mul_of_dvd_left ⟨a / 3, by omega⟩ (a + 2)
        · exact dvd_mul_of_dvd_right ⟨(a + 2) / 3, by omega⟩ a
      have h9m2 : 3 ^ 2 ∣ a * (a + 2) := by
        rw [← hm2_eq_prod]
        exact (powerful_iff_prime_sq (by omega)).mp hm2_pow 3 Nat.prime_three h3m2
      by_cases h3a : 3 ∣ a
      · have hn3a2 : ¬ 3 ∣ a + 2 := by intro h; omega
        have hcop9 : (3 ^ 2).Coprime (a + 2) :=
          (Nat.prime_three.coprime_iff_not_dvd.mpr hn3a2).pow_left 2
        have h9a : 9 ∣ a := hcop9.dvd_of_dvd_mul_right h9m2
        exact Or.inr (Or.inl (by dsimp [m]; omega))
      · have hcop9 : (3 ^ 2).Coprime a :=
          (Nat.prime_three.coprime_iff_not_dvd.mpr h3a).pow_left 2
        have h9a2 : 9 ∣ a + 2 := hcop9.dvd_of_dvd_mul_left h9m2
        exact Or.inr (Or.inr (by dsimp [m]; omega))
  have hm27 : 27 ≤ m := by
    by_contra hlt27
    have h4cases : m = 8 ∨ m = 9 ∨ m = 17 ∨ m = 19 := by omega
    rcases h4cases with h8 | h9 | h17 | h19
    · rw [h8] at hm2_pow
      exact absurd ((powerful_iff_prime_sq (by decide)).mp hm2_pow 7 (by decide) (by decide)) (by decide)
    · rw [h9] at hm2_pow
      exact absurd ((powerful_iff_prime_sq (by decide)).mp hm2_pow 5 (by decide) (by decide)) (by decide)
    · rw [h17] at hm_pow
      exact absurd ((powerful_iff_prime_sq (by decide)).mp hm_pow 17 (by decide) (by decide)) (by decide)
    · rw [h19] at hm_pow
      exact absurd ((powerful_iff_prime_sq (by decide)).mp hm_pow 19 (by decide) (by decide)) (by decide)
  obtain ⟨u, v, hu, hv, hvsf, hm_eq⟩ := (h2 m hm_pos).mp hm_pow
  obtain ⟨w, z, hw, hz, hzsf, hm2_eq⟩ := (h2 (m ^ 2 - 1) hm2_pos).mp hm2_pow
  have hcop_mm2 : Nat.Coprime m (m ^ 2 - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let p := (Nat.gcd m (m ^ 2 - 1)).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hpm : p ∣ m := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left m (m ^ 2 - 1))
    have hpm2 : p ∣ m ^ 2 - 1 := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right m (m ^ 2 - 1))
    have hpm_sq : p ∣ m ^ 2 := by rw [sq]; exact dvd_mul_of_dvd_left hpm m
    have hm2_ge1 : 1 ≤ m ^ 2 := by nlinarith
    have hsq_eq : (m ^ 2 - 1) + 1 = m ^ 2 := Nat.sub_add_cancel hm2_ge1
    rw [← hsq_eq] at hpm_sq
    exact hp.not_dvd_one ((Nat.dvd_add_right hpm2).mp hpm_sq)
  have hvm : v ∣ m := hm_eq ▸ dvd_mul_of_dvd_right ⟨v ^ 2, by ring⟩ (u ^ 2)
  have hzm2 : z ∣ m ^ 2 - 1 := hm2_eq ▸ dvd_mul_of_dvd_right ⟨z ^ 2, by ring⟩ (w ^ 2)
  have hcop_vz : Nat.Coprime v z := (hcop_mm2.coprime_dvd_left hvm).coprime_dvd_right hzm2
  exact ⟨m, u, v, w, z, hm27, hm_mod4, hm_mod9, hu, hv, hvsf, hm_eq, hw, hz, hzsf, hm2_eq, hcop_vz⟩

end OMA.R_Erdos137_erdos_137_R1_H1_R1_H1_R1
