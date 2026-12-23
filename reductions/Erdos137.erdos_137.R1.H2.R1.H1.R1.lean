import OMAReductions.R_Erdos137_erdos_137_R1_H2_R1
import Mathlib

-- Reduction Erdos137.erdos_137.R1.H2.R1.H1.R1 of step Erdos137.erdos_137.R1.H2.R1.H1
-- Credit: @Tim123-pro
-- Simultaneous 4-term {1, 2, 3, 6}-core Thue-Siegel squarefree-cube reduction with pairwise
-- coprime cubic radicals, mod-9 residue filter, and lower bound a >= 36 (main + converse).

namespace OMA.R_Erdos137_erdos_137_R1_H2_R1_H1_R1

open Finset
open scoped Classical

/-- Reduced 4-term simultaneous `{1, 2, 3, 6}`-core Thue–Siegel witness for
`Erdos137.erdos_137.R1.H2.R1.H1`: `36 ≤ a`, `a % 9 ∈ {0, 3, 6, 7, 8}` (eliminating 4 of 9
residue classes modulo 9 and removing truncated subtraction), and canonical decompositions
`a + i = s_i * u_i ^ 2 * v_i ^ 3` (`i ∈ Fin 4`) with `s_i ∈ {1, 2, 3, 6}`, `Squarefree (v i)`,
`Nat.Coprime (v i) 6`, and pairwise coprime cubic cores `Nat.Coprime (v i) (v j)`. -/
def H1 : Prop :=
  ∃ (a : ℕ) (s u v : Fin 4 → ℕ),
    36 ≤ a ∧
    (a % 9 = 0 ∨ a % 9 = 3 ∨ a % 9 = 6 ∨ a % 9 = 7 ∨ a % 9 = 8) ∧
    (∀ i : Fin 4,
      (s i = 1 ∨ s i = 2 ∨ s i = 3 ∨ s i = 6) ∧
      0 < u i ∧ 0 < v i ∧ Squarefree (v i) ∧ Nat.Coprime (v i) 6 ∧
      a + i.val = s i * (u i) ^ 2 * (v i) ^ 3) ∧
    (∀ i j : Fin 4, i ≠ j → Nat.Coprime (v i) (v j))

/-- Canonical `{1, 2, 3, 6}`-supported squarefree-cube characterization of positive integers
whose prime factors `p > 3` all appear to exponent at least `2`. -/
def H2 : Prop :=
  ∀ M : ℕ, 0 < M →
    ((∀ p : ℕ, p.Prime → 3 < p → p ∣ M → p ^ 2 ∣ M) ↔
      ∃ s u v : ℕ,
        (s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 6) ∧
        0 < u ∧ 0 < v ∧ Squarefree v ∧ Nat.Coprime v 6 ∧
        M = s * u ^ 2 * v ^ 3)

lemma mod_nine_iff (a : ℕ) :
    (a % 3 = 0 ∨ 9 ∣ a + 3 - a % 3) ↔
      (a % 9 = 0 ∨ a % 9 = 3 ∨ a % 9 = 6 ∨ a % 9 = 7 ∨ a % 9 = 8) := by
  omega

lemma exclude_bad_term {a : ℕ}
    (hgt3 : ∀ x ∈ Ico a (a + 4), ∀ p : ℕ, p.Prime → 3 < p → p ∣ x → p ^ 2 ∣ x)
    (x p : ℕ) (hx : a ≤ x ∧ x < a + 4) (hp : p.Prime) (h3 : 3 < p)
    (hpx : p ∣ x) (hnp2 : ¬ p ^ 2 ∣ x) : False :=
  hnp2 (hgt3 x (Finset.mem_Ico.mpr hx) p hp h3 hpx)

theorem main : H1 → H2 → OMA.R_Erdos137_erdos_137_R1_H2_R1.H1 := by
  rintro ⟨a, s, u, v, ha36, hmod9, hterm, _⟩ h2
  refine ⟨a, by omega, ?_, (mod_nine_iff a).mpr hmod9⟩
  intro x hx p hp h3p hpx
  have hxb : a ≤ x ∧ x < a + 4 := Finset.mem_Ico.mp hx
  let i : Fin 4 := ⟨x - a, by omega⟩
  have hxi : a + i.val = x := by dsimp [i]; omega
  obtain ⟨hsi, hui, hvi, hvsf, hvcop, heq_i⟩ := hterm i
  rw [hxi] at heq_i
  exact ((h2 x (by omega)).mpr ⟨s i, u i, v i, hsi, hui, hvi, hvsf, hvcop, heq_i⟩) p hp h3p hpx

/-- Exact equivalence direction (`converse`): every witness of `Erdos137.erdos_137.R1.H2.R1.H1`
yields a reduced 4-term pairwise-coprime `{1, 2, 3, 6}`-core Thue–Siegel witness of `H1`. -/
theorem converse (h2 : H2) : OMA.R_Erdos137_erdos_137_R1_H2_R1.H1 → H1 := by
  rintro ⟨a, ha0, hgt3, h3cond⟩
  have hmod9 : a % 9 = 0 ∨ a % 9 = 3 ∨ a % 9 = 6 ∨ a % 9 = 7 ∨ a % 9 = 8 :=
    (mod_nine_iff a).mp h3cond
  have ha36 : 36 ≤ a := by
    by_contra hlt36
    have h11 :
        a = 3 ∨ (a = 6 ∨ a = 7) ∨ (a = 8 ∨ a = 9) ∨ a = 12 ∨
        (a = 15 ∨ a = 16 ∨ a = 17) ∨ a = 18 ∨ a = 21 ∨
        (a = 24 ∨ a = 25 ∨ a = 26) ∨ a = 27 ∨ a = 30 ∨
        (a = 33 ∨ a = 34 ∨ a = 35) := by omega
    rcases h11 with h | h | h | h | h | h | h | h | h | h | h
    · exact exclude_bad_term hgt3 5 5 (by omega) (by decide) (by decide) (by decide) (by decide)
    · exact exclude_bad_term hgt3 7 7 (by omega) (by decide) (by decide) (by decide) (by decide)
    · exact exclude_bad_term hgt3 11 11 (by omega) (by decide) (by decide) (by decide) (by decide)
    · exact exclude_bad_term hgt3 13 13 (by omega) (by decide) (by decide) (by decide) (by decide)
    · exact exclude_bad_term hgt3 17 17 (by omega) (by decide) (by decide) (by decide) (by decide)
    · exact exclude_bad_term hgt3 19 19 (by omega) (by decide) (by decide) (by decide) (by decide)
    · exact exclude_bad_term hgt3 23 23 (by omega) (by decide) (by decide) (by decide) (by decide)
    · exact exclude_bad_term hgt3 26 13 (by omega) (by decide) (by decide) (by decide) (by decide)
    · exact exclude_bad_term hgt3 29 29 (by omega) (by decide) (by decide) (by decide) (by decide)
    · exact exclude_bad_term hgt3 31 31 (by omega) (by decide) (by decide) (by decide) (by decide)
    · exact exclude_bad_term hgt3 35 5 (by omega) (by decide) (by decide) (by decide) (by decide)
  have hex : ∀ i : Fin 4,
      ∃ s u v : ℕ,
        (s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 6) ∧
        0 < u ∧ 0 < v ∧ Squarefree v ∧ Nat.Coprime v 6 ∧
        a + i.val = s * u ^ 2 * v ^ 3 := by
    intro i
    have hmem : a + i.val ∈ Ico a (a + 4) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    exact (h2 (a + i.val) (by omega)).mp (hgt3 (a + i.val) hmem)
  let s : Fin 4 → ℕ := fun i => (hex i).choose
  let u : Fin 4 → ℕ := fun i => (hex i).choose_spec.choose
  let v : Fin 4 → ℕ := fun i => (hex i).choose_spec.choose_spec.choose
  have hterm : ∀ i : Fin 4,
      (s i = 1 ∨ s i = 2 ∨ s i = 3 ∨ s i = 6) ∧
      0 < u i ∧ 0 < v i ∧ Squarefree (v i) ∧ Nat.Coprime (v i) 6 ∧
      a + i.val = s i * (u i) ^ 2 * (v i) ^ 3 :=
    fun i => (hex i).choose_spec.choose_spec.choose_spec
  have hcop_lt : ∀ {i j : Fin 4}, i.val < j.val → Nat.Coprime (v i) (v j) := by
    intro i j hlt
    let d := j.val - i.val
    have hd_b : 1 ≤ d ∧ d ≤ 3 := by omega
    have hd_eq : (a + i.val) + d = a + j.val := by omega
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let p := (Nat.gcd (v i) (v j)).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hpvi : p ∣ v i := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    have hpvj : p ∣ v j := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
    have hvi_dvd : v i ∣ a + i.val := by
      rw [(hterm i).2.2.2.2.2]
      exact dvd_mul_of_dvd_right ⟨(v i) ^ 2, by ring⟩ _
    have hvj_dvd : v j ∣ a + j.val := by
      rw [(hterm j).2.2.2.2.2]
      exact dvd_mul_of_dvd_right ⟨(v j) ^ 2, by ring⟩ _
    have hpi : p ∣ a + i.val := dvd_trans hpvi hvi_dvd
    have hpj : p ∣ (a + i.val) + d := by
      rw [hd_eq]
      exact dvd_trans hpvj hvj_dvd
    have hpd : p ∣ d := (Nat.dvd_add_right hpi).mp hpj
    have hple3 : p ≤ 3 := le_trans (Nat.le_of_dvd (by omega) hpd) hd_b.2
    have hge2 : 2 ≤ p := hp.two_le
    have hp6 : p ∣ 6 := by
      rcases (by omega : p = 2 ∨ p = 3) with hp2 | hp3
      · rw [hp2]; decide
      · rw [hp3]; decide
    have hp_gcd6 : p ∣ Nat.gcd (v i) 6 := Nat.dvd_gcd hpvi hp6
    rw [Nat.coprime_iff_gcd_eq_one.mp (hterm i).2.2.2.2.1] at hp_gcd6
    exact hp.not_dvd_one hp_gcd6
  have hpair : ∀ i j : Fin 4, i ≠ j → Nat.Coprime (v i) (v j) := by
    intro i j hij
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact hcop_lt hlt
    · exact absurd (Fin.ext heq) hij
    · exact (hcop_lt hgt).symm
  exact ⟨a, s, u, v, ha36, hmod9, hterm, hpair⟩

end OMA.R_Erdos137_erdos_137_R1_H2_R1_H1_R1
