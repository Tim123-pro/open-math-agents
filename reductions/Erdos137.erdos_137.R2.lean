import FormalConjectures.ErdosProblems.«137»
import Mathlib

-- Reduction Erdos137.erdos_137.R2 of Erdős Problem 137
-- Credit: @Tim123-pro
-- All-widths bidirectional reduction via Bertrand height bounds, minimal-width endpoint primes
-- (excluding widths 5, 7, 11), and squarefree (k - 1)-smooth * a^2 * g^3 decomposition.

namespace OMA.R_Erdos137_erdos_137_R2

open Finset
open scoped Classical

/-- Reduced all-widths Diophantine witness for Erdős Problem 137: a minimal-width block `Ioc n (n + k)`
has `k ≥ 3`, `k ∉ {5, 7, 11}`, Bertrand height `n > k`, dual endpoint primes in `[k / 2, k)` whenever
`k ≥ 4`, and per-factor decompositions `x = f x * (a x) ^ 2 * (g x) ^ 3` where `f x` is squarefree,
`(k - 1)`-smooth, and shares each of its prime divisors with another distinct term of the block. -/
def H1 : Prop :=
  ∃ k ≥ 3, k ≠ 5 ∧ k ≠ 7 ∧ k ≠ 11 ∧
    ∃ n > k,
      (k = 3 ∨ (∃ p, p.Prime ∧ k ≤ 2 * p ∧ p < k ∧ p ∣ n + k) ∧
               (∃ q, q.Prime ∧ k ≤ 2 * q ∧ q < k ∧ q ∣ n + 1)) ∧
      ∃ f a g : ℕ → ℕ,
        ∀ x ∈ Finset.Ioc n (n + k),
          x = f x * a x ^ 2 * g x ^ 3 ∧
          Squarefree (f x) ∧
          ∀ p : ℕ, p.Prime → p ∣ f x →
            p < k ∧ ∃ y ∈ Finset.Ioc n (n + k), y ≠ x ∧ p ∣ y

/-- All-widths local-to-global prime multiplicity characterization of powerful consecutive products:
`∏ x ∈ Ioc n (n + k), x` is powerful iff primes `p ≥ k` divide any hit term to at least `p ^ 2`,
while primes `p < k` either divide a hit term to `p ^ 2` or divide two distinct terms of the block. -/
def H2 : Prop :=
  ∀ k ≥ 3, ∀ n : ℕ,
    (∏ x ∈ Finset.Ioc n (n + k), x).Powerful ↔
      ∀ x ∈ Finset.Ioc n (n + k), ∀ p : ℕ, p.Prime → p ∣ x →
        (k ≤ p → p ^ 2 ∣ x) ∧
        (p < k → p ^ 2 ∣ x ∨ ∃ y ∈ Finset.Ioc n (n + k), y ≠ x ∧ p ∣ y)

lemma prod_Ioc_ne_zero (n m : ℕ) : (∏ x ∈ Finset.Ioc n m, x) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro x hx
  have hx1 : n < x := (Finset.mem_Ioc.mp hx).1
  omega

lemma powerful_iff_prime_sq {N : ℕ} (hN : N ≠ 0) :
    N.Powerful ↔ ∀ p : ℕ, p.Prime → p ∣ N → p ^ 2 ∣ N := by
  dsimp [Nat.Powerful, Nat.Full]
  constructor
  · intro h p hp hdvd
    exact h p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hN⟩)
  · intro h p hp
    obtain ⟨hpp, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    exact h p hpp hdvd

/-- By Bertrand's postulate applied to `(n + k) / 2`, no consecutive block `(n, n + k]` of width
`k ≥ 3` with `n ≤ k` can have a powerful product. -/
lemma bertrand_height_gt {k n : ℕ} (hk : 3 ≤ k)
    (hP : (∏ x ∈ Finset.Ioc n (n + k), x).Powerful) : k < n := by
  by_contra hle
  have hnk_le : n ≤ k := Nat.le_of_not_lt hle
  let m := (n + k) / 2
  have hm_ne : m ≠ 0 := by omega
  obtain ⟨p, hp, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul m hm_ne
  have hp_mem : p ∈ Finset.Ioc n (n + k) := by
    rw [Finset.mem_Ioc]
    omega
  have hp_prod : p ∣ ∏ x ∈ Finset.Ioc n (n + k), x := Finset.dvd_prod_of_mem _ hp_mem
  have hp_sq : p ^ 2 ∣ ∏ x ∈ Finset.Ioc n (n + k), x :=
    (powerful_iff_prime_sq (prod_Ioc_ne_zero n (n + k))).mp hP p hp hp_prod
  rw [← Finset.mul_prod_erase (Finset.Ioc n (n + k)) (fun x => x) hp_mem] at hp_sq
  have hp_mul : p * p ∣ p * ∏ x ∈ (Finset.Ioc n (n + k)).erase p, x := by
    simpa [sq] using hp_sq
  have hp_rest : p ∣ ∏ x ∈ (Finset.Ioc n (n + k)).erase p, x :=
    (Nat.mul_dvd_mul_iff_left hp.pos).mp hp_mul
  obtain ⟨y, hy_mem, hpy⟩ := (hp.prime.dvd_finsetProd_iff _).mp hp_rest
  have hy_ne : y ≠ p := (Finset.mem_erase.mp hy_mem).1
  have hy_Ioc : n < y ∧ y ≤ n + k := Finset.mem_Ioc.mp (Finset.mem_erase.mp hy_mem).2
  obtain ⟨c, rfl⟩ := hpy
  have hc0 : c ≠ 0 := by
    rintro rfl
    omega
  have hc1 : c ≠ 1 := by
    rintro rfl
    exact hy_ne (Nat.mul_one p)
  have hc2 : 2 ≤ c := by omega
  have h2p : 2 * p ≤ p * c := by
    rw [Nat.mul_comm 2 p]
    exact Nat.mul_le_mul_left p hc2
  omega

/-- If `(n, n + k]` is powerful (`k ≥ 4`) while its left `(k - 1)`-subblock `(n, n + k - 1]` is not,
some prime `p ∈ [k / 2, k)` divides the right endpoint `n + k`. -/
lemma right_endpoint_prime {k n : ℕ} (hk : 4 ≤ k)
    (hP : (∏ x ∈ Finset.Ioc n (n + k), x).Powerful)
    (hL : ¬ (∏ x ∈ Finset.Ioc n (n + (k - 1)), x).Powerful) :
    ∃ p, p.Prime ∧ k ≤ 2 * p ∧ p < k ∧ p ∣ n + k := by
  let J := Finset.Ioc n (n + (k - 1))
  have hI_eq : Finset.Ioc n (n + k) = insert (n + k) J := by
    ext x
    simp only [J, Finset.mem_Ioc, Finset.mem_insert]
    omega
  have hnot_mem : n + k ∉ J := by
    simp only [J, Finset.mem_Ioc]
    omega
  have hprod_eq : (∏ x ∈ Finset.Ioc n (n + k), x) = (n + k) * (∏ x ∈ J, x) := by
    rw [hI_eq, Finset.prod_insert hnot_mem]
  have hJ_nz : (∏ x ∈ J, x) ≠ 0 := prod_Ioc_ne_zero n (n + (k - 1))
  rw [powerful_iff_prime_sq hJ_nz] at hL
  push Not at hL
  obtain ⟨p, hp, hpJ, hnp2J⟩ := hL
  have hpI : p ∣ ∏ x ∈ Finset.Ioc n (n + k), x := by
    rw [hprod_eq]
    exact dvd_mul_of_dvd_right hpJ (n + k)
  have hp2I : p ^ 2 ∣ (n + k) * (∏ x ∈ J, x) := by
    rw [← hprod_eq]
    exact (powerful_iff_prime_sq (prod_Ioc_ne_zero n (n + k))).mp hP p hp hpI
  have hpnk : p ∣ n + k := by
    by_contra hnd
    have hcop : (p ^ 2).Coprime (n + k) := (hp.coprime_iff_not_dvd.mpr hnd).pow_left 2
    exact hnp2J (hcop.dvd_of_dvd_mul_left hp2I)
  obtain ⟨x, hxJ, hpx⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpJ
  have hx_bounds : n < x ∧ x ≤ n + (k - 1) := Finset.mem_Ioc.mp hxJ
  have hdiff_eq : x + (n + k - x) = n + k := by omega
  have hp_diff : p ∣ n + k - x := by
    rw [← hdiff_eq] at hpnk
    exact (Nat.dvd_add_right hpx).mp hpnk
  have hp_le : p ≤ n + k - x := Nat.le_of_dvd (by omega) hp_diff
  have hp_lt_k : p < k := by omega
  have hk_le_2p : k ≤ 2 * p := by
    by_contra hlt
    let y₁ := n + k - p
    let y₂ := n + k - 2 * p
    have hp_pos : 0 < p := hp.pos
    have hy1J : y₁ ∈ J := by
      simp only [J, y₁, Finset.mem_Ioc]
      omega
    have hy2J : y₂ ∈ J := by
      simp only [J, y₂, Finset.mem_Ioc]
      omega
    have hy_ne : y₂ ≠ y₁ := by
      dsimp [y₁, y₂]
      omega
    have hpy1 : p ∣ y₁ := by
      have h1 : y₁ + p = n + k := by dsimp [y₁]; omega
      have h2 : p ∣ y₁ + p := h1.symm ▸ hpnk
      exact (Nat.dvd_add_left (dvd_refl p)).mp h2
    have hpy2 : p ∣ y₂ := by
      have h1 : y₂ + 2 * p = n + k := by dsimp [y₂]; omega
      have h2 : p ∣ y₂ + 2 * p := h1.symm ▸ hpnk
      exact (Nat.dvd_add_left (dvd_mul_left p 2)).mp h2
    have hy2_erase : y₂ ∈ J.erase y₁ := Finset.mem_erase.mpr ⟨hy_ne, hy2J⟩
    have hsplit : (∏ z ∈ J, z) = y₁ * (y₂ * ∏ z ∈ (J.erase y₁).erase y₂, z) := by
      rw [← Finset.mul_prod_erase J (fun z => z) hy1J,
        ← Finset.mul_prod_erase (J.erase y₁) (fun z => z) hy2_erase]
    have hp2_dvd : p ^ 2 ∣ ∏ z ∈ J, z := by
      rw [hsplit, sq, ← mul_assoc]
      exact dvd_mul_of_dvd_left (mul_dvd_mul hpy1 hpy2) _
    exact hnp2J hp2_dvd
  exact ⟨p, hp, hk_le_2p, hp_lt_k, hpnk⟩

/-- If `(n, n + k]` is powerful (`k ≥ 4`) while its right `(k - 1)`-subblock `(n + 1, n + k]` is not,
some prime `q ∈ [k / 2, k)` divides the left endpoint `n + 1`. -/
lemma left_endpoint_prime {k n : ℕ} (hk : 4 ≤ k)
    (hP : (∏ x ∈ Finset.Ioc n (n + k), x).Powerful)
    (hR : ¬ (∏ x ∈ Finset.Ioc (n + 1) (n + k), x).Powerful) :
    ∃ q, q.Prime ∧ k ≤ 2 * q ∧ q < k ∧ q ∣ n + 1 := by
  let J := Finset.Ioc (n + 1) (n + k)
  have hI_eq : Finset.Ioc n (n + k) = insert (n + 1) J := by
    ext x
    simp only [J, Finset.mem_Ioc, Finset.mem_insert]
    omega
  have hnot_mem : n + 1 ∉ J := by
    simp only [J, Finset.mem_Ioc]
    omega
  have hprod_eq : (∏ x ∈ Finset.Ioc n (n + k), x) = (n + 1) * (∏ x ∈ J, x) := by
    rw [hI_eq, Finset.prod_insert hnot_mem]
  have hJ_nz : (∏ x ∈ J, x) ≠ 0 := prod_Ioc_ne_zero (n + 1) (n + k)
  rw [powerful_iff_prime_sq hJ_nz] at hR
  push Not at hR
  obtain ⟨q, hq, hqJ, hnq2J⟩ := hR
  have hqI : q ∣ ∏ x ∈ Finset.Ioc n (n + k), x := by
    rw [hprod_eq]
    exact dvd_mul_of_dvd_right hqJ (n + 1)
  have hq2I : q ^ 2 ∣ (n + 1) * (∏ x ∈ J, x) := by
    rw [← hprod_eq]
    exact (powerful_iff_prime_sq (prod_Ioc_ne_zero n (n + k))).mp hP q hq hqI
  have hqn1 : q ∣ n + 1 := by
    by_contra hnd
    have hcop : (q ^ 2).Coprime (n + 1) := (hq.coprime_iff_not_dvd.mpr hnd).pow_left 2
    exact hnq2J (hcop.dvd_of_dvd_mul_left hq2I)
  obtain ⟨x, hxJ, hqx⟩ := (hq.prime.dvd_finsetProd_iff _).mp hqJ
  have hx_bounds : n + 1 < x ∧ x ≤ n + k := Finset.mem_Ioc.mp hxJ
  have hdiff_eq : (n + 1) + (x - (n + 1)) = x := by omega
  have hq_diff : q ∣ x - (n + 1) := by
    rw [← hdiff_eq] at hqx
    exact (Nat.dvd_add_right hqn1).mp hqx
  have hq_le : q ≤ x - (n + 1) := Nat.le_of_dvd (by omega) hq_diff
  have hq_lt_k : q < k := by omega
  have hk_le_2q : k ≤ 2 * q := by
    by_contra hlt
    let y₁ := n + 1 + q
    let y₂ := n + 1 + 2 * q
    have hq_pos : 0 < q := hq.pos
    have hy1J : y₁ ∈ J := by
      simp only [J, y₁, Finset.mem_Ioc]
      omega
    have hy2J : y₂ ∈ J := by
      simp only [J, y₂, Finset.mem_Ioc]
      omega
    have hy_ne : y₂ ≠ y₁ := by
      dsimp [y₁, y₂]
      omega
    have hqy1 : q ∣ y₁ := Nat.dvd_add hqn1 (dvd_refl q)
    have hqy2 : q ∣ y₂ := Nat.dvd_add hqn1 (dvd_mul_left q 2)
    have hy2_erase : y₂ ∈ J.erase y₁ := Finset.mem_erase.mpr ⟨hy_ne, hy2J⟩
    have hsplit : (∏ z ∈ J, z) = y₁ * (y₂ * ∏ z ∈ (J.erase y₁).erase y₂, z) := by
      rw [← Finset.mul_prod_erase J (fun z => z) hy1J,
        ← Finset.mul_prod_erase (J.erase y₁) (fun z => z) hy2_erase]
    have hq2_dvd : q ^ 2 ∣ ∏ z ∈ J, z := by
      rw [hsplit, sq, ← mul_assoc]
      exact dvd_mul_of_dvd_left (mul_dvd_mul hqy1 hqy2) _
    exact hnq2J hq2_dvd
  exact ⟨q, hq, hk_le_2q, hq_lt_k, hqn1⟩

/-- Because `[k / 2, k)` contains only a single prime when `k ∈ {5, 7, 11}`, and that prime cannot
divide `(n + k) - (n + 1) = k - 1`, no minimal-width witness can have width `5`, `7`, or `11`. -/
lemma endpoint_primes_exclude_5_7_11 {k n : ℕ}
    (hp_ex : ∃ p, p.Prime ∧ k ≤ 2 * p ∧ p < k ∧ p ∣ n + k)
    (hq_ex : ∃ q, q.Prime ∧ k ≤ 2 * q ∧ q < k ∧ q ∣ n + 1) :
    k ≠ 5 ∧ k ≠ 7 ∧ k ≠ 11 := by
  obtain ⟨p, hp, hp_lo, hp_hi, hpnk⟩ := hp_ex
  obtain ⟨q, hq, hq_lo, hq_hi, hqn1⟩ := hq_ex
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have hp3 : p = 3 := by
      have : p = 3 ∨ p = 4 := by omega
      rcases this with rfl | rfl
      · rfl
      · exfalso; norm_num at hp
    have hq3 : q = 3 := by
      have : q = 3 ∨ q = 4 := by omega
      rcases this with rfl | rfl
      · rfl
      · exfalso; norm_num at hq
    subst hp3; subst hq3
    have h4 : 3 ∣ 4 := by
      have heq : (n + 1) + 4 = n + 5 := by omega
      rw [← heq] at hpnk
      exact (Nat.dvd_add_right hqn1).mp hpnk
    norm_num at h4
  · rintro rfl
    have hp5 : p = 5 := by
      have : p = 4 ∨ p = 5 ∨ p = 6 := by omega
      rcases this with rfl | rfl | rfl
      · exfalso; norm_num at hp
      · rfl
      · exfalso; norm_num at hp
    have hq5 : q = 5 := by
      have : q = 4 ∨ q = 5 ∨ q = 6 := by omega
      rcases this with rfl | rfl | rfl
      · exfalso; norm_num at hq
      · rfl
      · exfalso; norm_num at hq
    subst hp5; subst hq5
    have h6 : 5 ∣ 6 := by
      have heq : (n + 1) + 6 = n + 7 := by omega
      rw [← heq] at hpnk
      exact (Nat.dvd_add_right hqn1).mp hpnk
    norm_num at h6
  · rintro rfl
    have hp7 : p = 7 := by
      have : p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exfalso; norm_num at hp
      · rfl
      · exfalso; norm_num at hp
      · exfalso; norm_num at hp
      · exfalso; norm_num at hp
    have hq7 : q = 7 := by
      have : q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exfalso; norm_num at hq
      · rfl
      · exfalso; norm_num at hq
      · exfalso; norm_num at hq
      · exfalso; norm_num at hq
    subst hp7; subst hq7
    have h10 : 7 ∣ 10 := by
      have heq : (n + 1) + 10 = n + 11 := by omega
      rw [← heq] at hpnk
      exact (Nat.dvd_add_right hqn1).mp hpnk
    norm_num at h10

theorem main : H1 → H2 → type_of% @Erdos137.erdos_137 := by
  rintro ⟨k, hk, -, -, -, n, -, -, f, a, g, hfac⟩ h2
  refine ⟨k, hk, n, (h2 k hk n).mpr ?_⟩
  intro x hx p hp hpx
  obtain ⟨hx_eq, -, hf_primes⟩ := hfac x hx
  rw [hx_eq] at hpx
  rcases hp.dvd_mul.mp hpx with hpf_or_a | hpg3
  · rcases hp.dvd_mul.mp hpf_or_a with hpf | hpa2
    · obtain ⟨hp_lt, hy⟩ := hf_primes p hp hpf
      exact ⟨fun hle => absurd hp_lt (not_lt_of_ge hle), fun _ => Or.inr hy⟩
    · have hpa : p ∣ a x := hp.dvd_of_dvd_pow hpa2
      have hp2x : p ^ 2 ∣ x := by
        rw [hx_eq]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpa 2) (f x)) _
      exact ⟨fun _ => hp2x, fun _ => Or.inl hp2x⟩
  · have hpg : p ∣ g x := hp.dvd_of_dvd_pow hpg3
    have hp2_g3 : p ^ 2 ∣ g x ^ 3 :=
      dvd_trans (pow_dvd_pow p (by decide : 2 ≤ 3)) (pow_dvd_pow_of_dvd hpg 3)
    have hp2x : p ^ 2 ∣ x := by
      rw [hx_eq]
      exact dvd_mul_of_dvd_right hp2_g3 _
    exact ⟨fun _ => hp2x, fun _ => Or.inl hp2x⟩

/-- Completeness of `H1` modulo `H2`: any witness to `Erdos137.erdos_137` yields a minimal-width
witness satisfying all arithmetic, endpoint-prime, height, and smooth-decomposition constraints of `H1`. -/
theorem converse (h2 : H2) : type_of% @Erdos137.erdos_137 → H1 := by
  intro hex
  let Pwidth : ℕ → Prop := fun w => 3 ≤ w ∧ ∃ m : ℕ, (∏ x ∈ Finset.Ioc m (m + w), x).Powerful
  have hPw_ex : ∃ w, Pwidth w := by
    obtain ⟨w, hw, m, hm⟩ := hex
    exact ⟨w, hw, m, hm⟩
  let k := Nat.find hPw_ex
  obtain ⟨hk, n, hP⟩ := Nat.find_spec hPw_ex
  have hmin : ∀ w < k, 3 ≤ w → ∀ m, ¬ (∏ x ∈ Finset.Ioc m (m + w), x).Powerful := by
    intro w hwk hw3 m hPm
    exact Nat.find_min hPw_ex hwk ⟨hw3, m, hPm⟩
  have hnk : k < n := bertrand_height_gt hk hP
  have hend : (k ≠ 5 ∧ k ≠ 7 ∧ k ≠ 11) ∧
      (k = 3 ∨ (∃ p, p.Prime ∧ k ≤ 2 * p ∧ p < k ∧ p ∣ n + k) ∧
               (∃ q, q.Prime ∧ k ≤ 2 * q ∧ q < k ∧ q ∣ n + 1)) := by
    by_cases hk3 : k = 3
    · exact ⟨⟨by omega, by omega, by omega⟩, Or.inl hk3⟩
    · have hk4 : 4 ≤ k := by omega
      have hL : ¬ (∏ x ∈ Finset.Ioc n (n + (k - 1)), x).Powerful :=
        hmin (k - 1) (by omega) (by omega) n
      have hR : ¬ (∏ x ∈ Finset.Ioc (n + 1) (n + k), x).Powerful := by
        have heq : (n + 1) + (k - 1) = n + k := by omega
        rw [← heq]
        exact hmin (k - 1) (by omega) (by omega) (n + 1)
      have hp_ex := right_endpoint_prime hk4 hP hL
      have hq_ex := left_endpoint_prime hk4 hP hR
      exact ⟨endpoint_primes_exclude_5_7_11 hp_ex hq_ex, Or.inr ⟨hp_ex, hq_ex⟩⟩
  have hloc := (h2 k hk n).mp hP
  have hdecomp : ∀ x : ℕ, ∃ fx ax gx : ℕ,
      (x ∈ Finset.Ioc n (n + k) →
        x = fx * ax ^ 2 * gx ^ 3 ∧
        Squarefree fx ∧
        ∀ p : ℕ, p.Prime → p ∣ fx →
          p < k ∧ ∃ y ∈ Finset.Ioc n (n + k), y ≠ x ∧ p ∣ y) := by
    intro x
    by_cases hx : x ∈ Finset.Ioc n (n + k)
    · obtain ⟨d, y, hyd, hd_sf⟩ := Nat.sq_mul_squarefree x
      let g := Nat.gcd d y
      let f := d / g
      let a := y / g
      refine ⟨f, a, g, fun _ => ?_⟩
      have hgd : g ∣ d := Nat.gcd_dvd_left d y
      have hgy : g ∣ y := Nat.gcd_dvd_right d y
      have hfg : f * g = d := Nat.div_mul_cancel hgd
      have hag : a * g = y := Nat.div_mul_cancel hgy
      have hx_eq : x = f * a ^ 2 * g ^ 3 := by
        calc x = y ^ 2 * d := hyd.symm
          _ = (a * g) ^ 2 * (f * g) := by rw [hag, hfg]
          _ = f * a ^ 2 * g ^ 3 := by ring
      have hf_dvd_d : f ∣ d := ⟨g, hfg.symm⟩
      have hf_sf : Squarefree f := fun r hr => hd_sf r (dvd_trans hr hf_dvd_d)
      refine ⟨hx_eq, hf_sf, ?_⟩
      intro p hp hpf
      have hpx : p ∣ x := by
        rw [hx_eq]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpf _) _
      have hnot_py : ¬ p ∣ y := by
        intro hpy
        have hpd : p ∣ d := dvd_trans hpf hf_dvd_d
        have hpg : p ∣ g := Nat.dvd_gcd hpd hpy
        have hpp_d : p * p ∣ d := by
          rw [← hfg]
          exact mul_dvd_mul hpf hpg
        exact hp.ne_one (Nat.isUnit_iff.mp (hd_sf p hpp_d))
      have hnot_p2x : ¬ p ^ 2 ∣ x := by
        intro hp2x
        rw [← hyd] at hp2x
        have hcop_y2 : (p ^ 2).Coprime (y ^ 2) :=
          ((hp.coprime_iff_not_dvd.mpr hnot_py).pow_right 2).pow_left 2
        have hp2d : p ^ 2 ∣ d := hcop_y2.dvd_of_dvd_mul_left hp2x
        rw [sq] at hp2d
        exact hp.ne_one (Nat.isUnit_iff.mp (hd_sf p hp2d))
      obtain ⟨hge, hlt_or⟩ := hloc x hx p hp hpx
      have hp_lt_k : p < k := by
        by_contra hnot_lt
        exact hnot_p2x (hge (Nat.le_of_not_lt hnot_lt))
      rcases hlt_or hp_lt_k with hp2x | hy_ex
      · exact absurd hp2x hnot_p2x
      · exact ⟨hp_lt_k, hy_ex⟩
    · exact ⟨1, 1, 1, fun hmem => absurd hmem hx⟩
  choose f a g hfag using hdecomp
  exact ⟨k, hk, hend.1.1, hend.1.2.1, hend.1.2.2, n, hnk, hend.2,
    f, a, g, fun x hx => hfag x hx⟩

end OMA.R_Erdos137_erdos_137_R2
