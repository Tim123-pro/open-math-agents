import OMAReductions.R_Erdos137_erdos_137_R1_H2_R2
import Mathlib

-- Reduction Erdos137.erdos_137.R1.H2.R2.H1.R1 of step Erdos137.erdos_137.R1.H2.R2.H1
-- Credit: @Tim123-pro
-- Bidirectional width-4 quartic reduction: Bertrand lower bound (n >= 5, m >= 27),
-- mod-9 exclusion (9 | m or 9 | m + 1), odd powerful inner factor, and p > 3 squareness.

namespace OMA.R_Erdos137_erdos_137_R1_H2_R2_H1_R1

open Finset

/-- Reduced width-4 Diophantine witness for `Erdos137.erdos_137.R1.H2.R2.H1`: `5 ≤ n`, `27 ≤ m`,
`2 * m = (n + 1) * (n + 4)`, `2 * (m + 1) = (n + 2) * (n + 3)`, `9 ∣ m ∨ 9 ∣ m + 1` (eliminating
7 of 9 residue classes modulo 9), the odd member of `{n + 2, n + 3}` is itself `Powerful`, and
every prime `p > 3` dividing any factor of `Ioc n (n + 4)` divides that factor to at least `p ^ 2`. -/
def H1 : Prop :=
  ∃ n m : ℕ,
    5 ≤ n ∧ 27 ≤ m ∧
    2 * m = (n + 1) * (n + 4) ∧
    2 * (m + 1) = (n + 2) * (n + 3) ∧
    (9 ∣ m ∨ 9 ∣ m + 1) ∧
    ((Odd (n + 2) ∧ (n + 2).Powerful) ∨ (Odd (n + 3) ∧ (n + 3).Powerful)) ∧
    ∀ x ∈ Finset.Ioc n (n + 4), ∀ p : ℕ, p.Prime → 3 < p → p ∣ x → p ^ 2 ∣ x

/-- Local odd-prime characterization of integers of the form `2 ^ e * a ^ 2 * b ^ 3`. -/
def H2 : Prop :=
  ∀ M : ℕ, 0 < M →
    ((∃ e a b : ℕ, M = 2 ^ e * a ^ 2 * b ^ 3) ↔
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ M → p ^ 2 ∣ M)

lemma prod_four_eq (n : ℕ) :
    (∏ x ∈ Finset.Ioc n (n + 4), x) = ((n + 1) * (n + 4)) * ((n + 2) * (n + 3)) := by
  rw [Finset.prod_Ioc_succ_top (a := n) (b := n + 3) (by omega),
      Finset.prod_Ioc_succ_top (a := n) (b := n + 2) (by omega),
      Finset.prod_Ioc_succ_top (a := n) (b := n + 1) (by omega),
      Finset.prod_Ioc_succ_top (a := n) (b := n) (by omega)]
  simp only [Finset.Ioc_self, Finset.prod_empty, one_mul]
  ring

lemma prod_four_ne_zero (n : ℕ) : (∏ x ∈ Finset.Ioc n (n + 4), x) ≠ 0 := by
  rw [prod_four_eq]
  positivity

lemma powerful_iff_prime_sq {N : ℕ} (hN : N ≠ 0) :
    N.Powerful ↔ ∀ p : ℕ, p.Prime → p ∣ N → p ^ 2 ∣ N := by
  dsimp [Nat.Powerful, Nat.Full]
  constructor
  · intro h p hp hdvd
    exact h p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hN⟩)
  · intro h p hp
    obtain ⟨hpp, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    exact h p hpp hdvd

/-- Bertrand height bound for width 4: if `∏ x ∈ Ioc n (n + 4), x` is powerful, then `5 ≤ n`. -/
lemma bertrand_four_le_five {n : ℕ}
    (hP : (∏ x ∈ Finset.Ioc n (n + 4), x).Powerful) : 5 ≤ n := by
  by_contra hlt
  let m := (n + 4) / 2
  have hm_ne : m ≠ 0 := by omega
  obtain ⟨p, hp, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul m hm_ne
  have hp_mem : p ∈ Finset.Ioc n (n + 4) := by
    rw [Finset.mem_Ioc]; omega
  have hp_prod : p ∣ ∏ x ∈ Finset.Ioc n (n + 4), x := Finset.dvd_prod_of_mem _ hp_mem
  have hp_sq : p ^ 2 ∣ ∏ x ∈ Finset.Ioc n (n + 4), x :=
    (powerful_iff_prime_sq (prod_four_ne_zero n)).mp hP p hp hp_prod
  rw [← Finset.mul_prod_erase (Finset.Ioc n (n + 4)) (fun x => x) hp_mem] at hp_sq
  have hp_mul : p * p ∣ p * ∏ x ∈ (Finset.Ioc n (n + 4)).erase p, x := by
    simpa [sq] using hp_sq
  have hp_rest : p ∣ ∏ x ∈ (Finset.Ioc n (n + 4)).erase p, x :=
    (Nat.mul_dvd_mul_iff_left hp.pos).mp hp_mul
  obtain ⟨y, hy_mem, hpy⟩ := (hp.prime.dvd_finsetProd_iff _).mp hp_rest
  have hy_ne : y ≠ p := (Finset.mem_erase.mp hy_mem).1
  have hy_Ioc : n < y ∧ y ≤ n + 4 := Finset.mem_Ioc.mp (Finset.mem_erase.mp hy_mem).2
  obtain ⟨c, rfl⟩ := hpy
  have hc0 : c ≠ 0 := by rintro rfl; omega
  have hc1 : c ≠ 1 := by rintro rfl; exact hy_ne (Nat.mul_one p)
  have hc2 : 2 ≤ c := by omega
  have h2p : 2 * p ≤ p * c := by
    rw [Nat.mul_comm 2 p]
    exact Nat.mul_le_mul_left p hc2
  omega

lemma odd_prime_coprime_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : p.Coprime 2 :=
  hp.coprime_iff_not_dvd.mpr fun h =>
    hp2 (Or.resolve_left ((Nat.dvd_prime Nat.prime_two).mp h) hp.ne_one)

theorem main : H1 → H2 → OMA.R_Erdos137_erdos_137_R1_H2_R2.H1 := by
  rintro ⟨n, m, _, hm27, houter, hinner, h9, -, hgt3⟩ h2
  have hm_pos : 0 < m := by omega
  have hsq : IsSquare (8 * m + 9) := by
    refine ⟨2 * n + 5, ?_⟩
    have hcalc : (2 * n + 5) * (2 * n + 5) = 4 * ((n + 1) * (n + 4)) + 9 := by ring
    linarith
  have hleft : ∃ e a b : ℕ, m = 2 ^ e * a ^ 2 * b ^ 3 := by
    apply (h2 m hm_pos).mpr
    intro p hp hp2 hpm
    by_cases hp3 : p = 3
    · subst hp3
      rcases h9 with h9m | h9m1
      · exact h9m
      · exfalso
        obtain ⟨k1, hk1⟩ := hpm
        obtain ⟨k2, hk2⟩ := h9m1
        omega
    · have h3lt : 3 < p := by
        have hp_ge2 : 2 ≤ p := hp.two_le
        omega
      have hp2m : p ∣ (n + 1) * (n + 4) := houter ▸ dvd_mul_of_dvd_right hpm 2
      have hp2_prod : p ^ 2 ∣ 2 * m := by
        rw [houter]
        rcases hp.dvd_mul.mp hp2m with h1 | h4
        · have hmem : n + 1 ∈ Finset.Ioc n (n + 4) := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
          exact dvd_mul_of_dvd_left (hgt3 (n + 1) hmem p hp h3lt h1) _
        · have hmem : n + 4 ∈ Finset.Ioc n (n + 4) := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
          exact dvd_mul_of_dvd_right (hgt3 (n + 4) hmem p hp h3lt h4) _
      exact ((odd_prime_coprime_two hp hp2).pow_left 2).dvd_of_dvd_mul_left hp2_prod
  have hright : ∃ f c d : ℕ, m + 1 = 2 ^ f * c ^ 2 * d ^ 3 := by
    apply (h2 (m + 1) (by omega)).mpr
    intro p hp hp2 hpm1
    by_cases hp3 : p = 3
    · subst hp3
      rcases h9 with h9m | h9m1
      · exfalso
        obtain ⟨k1, hk1⟩ := hpm1
        obtain ⟨k2, hk2⟩ := h9m
        omega
      · exact h9m1
    · have h3lt : 3 < p := by
        have hp_ge2 : 2 ≤ p := hp.two_le
        omega
      have hp2m1 : p ∣ (n + 2) * (n + 3) := hinner ▸ dvd_mul_of_dvd_right hpm1 2
      have hp2_prod : p ^ 2 ∣ 2 * (m + 1) := by
        rw [hinner]
        rcases hp.dvd_mul.mp hp2m1 with h2_dvd | h3_dvd
        · have hmem : n + 2 ∈ Finset.Ioc n (n + 4) := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
          exact dvd_mul_of_dvd_left (hgt3 (n + 2) hmem p hp h3lt h2_dvd) _
        · have hmem : n + 3 ∈ Finset.Ioc n (n + 4) := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
          exact dvd_mul_of_dvd_right (hgt3 (n + 3) hmem p hp h3lt h3_dvd) _
      exact ((odd_prime_coprime_two hp hp2).pow_left 2).dvd_of_dvd_mul_left hp2_prod
  exact ⟨m, hm_pos, hsq, hleft, hright⟩

/-- Helper: if `u * v = 2 * (m + 1)` with `u.Coprime v`, `Odd u`, `u ≠ 0`, and odd primes dividing
`m + 1` divide `m + 1` to `p ^ 2`, then `u.Powerful`. -/
lemma odd_coprime_factor_powerful {u v m : ℕ} (huv : 2 * (m + 1) = u * v)
    (hcop : u.Coprime v) (hodd : Odd u) (hu0 : u ≠ 0)
    (hm1_odd : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ m + 1 → p ^ 2 ∣ m + 1) :
    u.Powerful := by
  rw [powerful_iff_prime_sq hu0]
  intro p hp hpu
  have hp2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hodd
    obtain ⟨c, hc⟩ := hpu
    omega
  have hp_2m1 : p ∣ 2 * (m + 1) := huv ▸ dvd_mul_of_dvd_left hpu v
  have hpm1 : p ∣ m + 1 := (odd_prime_coprime_two hp hp2).dvd_of_dvd_mul_left hp_2m1
  have hp2_uv : p ^ 2 ∣ u * v := huv ▸ dvd_mul_of_dvd_right (hm1_odd p hp hp2 hpm1) 2
  have hcop_pv : (p ^ 2).Coprime v := (hcop.coprime_dvd_left hpu).pow_left 2
  exact hcop_pv.dvd_of_dvd_mul_right hp2_uv

/-- Completeness of `H1` modulo `H2`: every witness to `Erdos137.erdos_137.R1.H2.R2.H1` yields
`n ≥ 5`, `m ≥ 27`, `9 ∣ m ∨ 9 ∣ m + 1`, an odd powerful inner term, and `p > 3` local squareness. -/
theorem converse (h2 : H2) : OMA.R_Erdos137_erdos_137_R1_H2_R2.H1 → H1 := by
  rintro ⟨m, hm_pos, ⟨r, hr⟩, hleft, hright⟩
  have hm_odd : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ m → p ^ 2 ∣ m :=
    (h2 m hm_pos).mp hleft
  have hm1_odd : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ m + 1 → p ^ 2 ∣ m + 1 :=
    (h2 (m + 1) (by omega)).mp hright
  have hr_odd : r % 2 = 1 := by
    have hmod : (r * r) % 2 = 1 := by rw [← hr]; omega
    rw [Nat.mul_mod] at hmod
    rcases (by omega : r % 2 = 0 ∨ r % 2 = 1) with h0 | h1
    · rw [h0] at hmod; omega
    · exact h1
  have hr5 : 5 ≤ r := by
    by_contra hlt
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with
      rfl | rfl | rfl | rfl | rfl <;> omega
  let n := (r - 5) / 2
  have hrn : r = 2 * n + 5 := by dsimp [n]; omega
  have houter : 2 * m = (n + 1) * (n + 4) := by
    have hexp : (2 * n + 5) * (2 * n + 5) = 4 * ((n + 1) * (n + 4)) + 9 := by ring
    rw [hrn, hexp] at hr
    omega
  have hinner : 2 * (m + 1) = (n + 2) * (n + 3) := by
    have hstep : (n + 2) * (n + 3) = (n + 1) * (n + 4) + 2 := by ring
    linarith
  have hP4 : (∏ x ∈ Finset.Ioc n (n + 4), x).Powerful := by
    rw [powerful_iff_prime_sq (prod_four_ne_zero n)]
    intro p hp hp_prod
    have h4mm1 : (∏ x ∈ Finset.Ioc n (n + 4), x) = 4 * (m * (m + 1)) := by
      rw [prod_four_eq, ← houter, ← hinner]; ring
    rw [h4mm1] at hp_prod ⊢
    by_cases hp2 : p = 2
    · subst hp2
      exact dvd_mul_right 4 (m * (m + 1))
    · have hcop4 : p.Coprime 4 := by
        rw [show 4 = 2 ^ 2 from rfl]
        exact (odd_prime_coprime_two hp hp2).pow_right 2
      have hpmm1 : p ∣ m * (m + 1) := hcop4.dvd_of_dvd_mul_left hp_prod
      rcases hp.dvd_mul.mp hpmm1 with hpm | hpm1
      · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (hm_odd p hp hp2 hpm) _) 4
      · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hm1_odd p hp hp2 hpm1) _) 4
  have hn5 : 5 ≤ n := bertrand_four_le_five hP4
  have hm27 : 27 ≤ m := by
    have h54 : 54 ≤ (n + 1) * (n + 4) := by nlinarith
    omega
  have h9 : 9 ∣ m ∨ 9 ∣ m + 1 := by
    rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with hm3 | hm3 | hm3
    · exact Or.inl (hm_odd 3 Nat.prime_three (by decide) ⟨m / 3, by omega⟩)
    · exfalso
      have hlhs : (8 * m + 9) % 3 = 2 := by omega
      have hrhs : (r * r) % 3 = ((r % 3) * (r % 3)) % 3 := Nat.mul_mod r r 3
      rw [hr, hrhs] at hlhs
      rcases (by omega : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2) with h | h | h <;>
        (rw [h] at hlhs; omega)
    · exact Or.inr (hm1_odd 3 Nat.prime_three (by decide) ⟨(m + 1) / 3, by omega⟩)
  have hcop_in : (n + 2).Coprime (n + 3) := by
    change (n + 2).Coprime ((n + 2) + 1)
    simp
  have hinner_pow : (Odd (n + 2) ∧ (n + 2).Powerful) ∨ (Odd (n + 3) ∧ (n + 3).Powerful) := by
    rcases (by omega : n % 2 = 1 ∨ n % 2 = 0) with hno | hne
    · refine Or.inl ⟨⟨(n + 1) / 2, by omega⟩, ?_⟩
      exact odd_coprime_factor_powerful hinner hcop_in ⟨(n + 1) / 2, by omega⟩ (by omega) hm1_odd
    · refine Or.inr ⟨⟨(n + 2) / 2, by omega⟩, ?_⟩
      have hinner' : 2 * (m + 1) = (n + 3) * (n + 2) := by linarith
      exact odd_coprime_factor_powerful hinner' hcop_in.symm ⟨(n + 2) / 2, by omega⟩ (by omega) hm1_odd
  have hgt3 : ∀ x ∈ Finset.Ioc n (n + 4), ∀ p : ℕ, p.Prime → 3 < p → p ∣ x → p ^ 2 ∣ x := by
    intro x hx p hp h3lt hpx
    have hx_b : n < x ∧ x ≤ n + 4 := Finset.mem_Ioc.mp hx
    have hp2 : p ≠ 2 := by omega
    have hcop_p2 : p.Coprime 2 := odd_prime_coprime_two hp hp2
    rcases (by omega : x = n + 1 ∨ x = n + 2 ∨ x = n + 3 ∨ x = n + 4) with
      rfl | rfl | rfl | rfl
    · have hp_2m : p ∣ 2 * m := houter.symm ▸ dvd_mul_of_dvd_left hpx (n + 4)
      have hp2_out : p ^ 2 ∣ (n + 1) * (n + 4) :=
        houter ▸ dvd_mul_of_dvd_right (hm_odd p hp hp2 (hcop_p2.dvd_of_dvd_mul_left hp_2m)) 2
      have hcop_y : (p ^ 2).Coprime (n + 4) := by
        refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left 2
        intro hpy
        have hp3 : p ∣ 3 := by
          have heq : (n + 1) + 3 = n + 4 := by omega
          rw [← heq] at hpy; exact (Nat.dvd_add_right hpx).mp hpy
        have hple3 : p ≤ 3 := Nat.le_of_dvd (by decide) hp3
        omega
      exact hcop_y.dvd_of_dvd_mul_right hp2_out
    · have hp_2m1 : p ∣ 2 * (m + 1) := hinner.symm ▸ dvd_mul_of_dvd_left hpx (n + 3)
      have hp2_in : p ^ 2 ∣ (n + 2) * (n + 3) :=
        hinner ▸ dvd_mul_of_dvd_right (hm1_odd p hp hp2 (hcop_p2.dvd_of_dvd_mul_left hp_2m1)) 2
      have hcop_y : (p ^ 2).Coprime (n + 3) := (hcop_in.coprime_dvd_left hpx).pow_left 2
      exact hcop_y.dvd_of_dvd_mul_right hp2_in
    · have hp_2m1 : p ∣ 2 * (m + 1) := hinner.symm ▸ dvd_mul_of_dvd_right hpx (n + 2)
      have hp2_in : p ^ 2 ∣ (n + 2) * (n + 3) :=
        hinner ▸ dvd_mul_of_dvd_right (hm1_odd p hp hp2 (hcop_p2.dvd_of_dvd_mul_left hp_2m1)) 2
      have hcop_y : (p ^ 2).Coprime (n + 2) := (hcop_in.symm.coprime_dvd_left hpx).pow_left 2
      exact hcop_y.dvd_of_dvd_mul_left hp2_in
    · have hp_2m : p ∣ 2 * m := houter.symm ▸ dvd_mul_of_dvd_right hpx (n + 1)
      have hp2_out : p ^ 2 ∣ (n + 1) * (n + 4) :=
        houter ▸ dvd_mul_of_dvd_right (hm_odd p hp hp2 (hcop_p2.dvd_of_dvd_mul_left hp_2m)) 2
      have hcop_y : (p ^ 2).Coprime (n + 1) := by
        refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left 2
        intro hpy
        have hp3 : p ∣ 3 := by
          have heq : (n + 1) + 3 = n + 4 := by omega
          rw [← heq] at hpx; exact (Nat.dvd_add_right hpy).mp hpx
        have hple3 : p ≤ 3 := Nat.le_of_dvd (by decide) hp3
        omega
      exact hcop_y.dvd_of_dvd_mul_left hp2_out
  exact ⟨n, m, hn5, hm27, houter, hinner, h9, hinner_pow, hgt3⟩

end OMA.R_Erdos137_erdos_137_R1_H2_R2_H1_R1
