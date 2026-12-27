import Sparse3D.Slab
import Sparse3D.Zeros
import Sparse3D.Recurrence

/-! Sharp one-dimensional zero counts on a finite recurrence rectangle.
Each nonzero column of a B^k solution misses at most 2k−1 heights.
Each nonzero row of an F^k solution misses at most k−1 sites. -/
namespace Sparse3D
namespace Lines
open Zeros
noncomputable section
def rho : ℝ := 3 + 2 * Real.sqrt 2
lemma rho_pos : 0 < rho := by unfold rho; positivity
lemma rho_eq : rho + rho⁻¹ = 6 := by
  have h := characteristicRoot_equation
  change (rho:ℂ) + (rho:ℂ)⁻¹ = 6 at h
  exact_mod_cast h

def vertical : ℕ → List ℝ
 | 0 => []
 | n+1 => rho :: rho⁻¹ :: vertical n

def horizontal : ℕ → List ℝ
 | 0 => []
 | n+1 => 1 :: horizontal n

@[simp] lemma vertical_length (n) : (vertical n).length = 2*n := by
  induction n <;> simp_all [vertical]
  omega
@[simp] lemma horizontal_length (n) : (horizontal n).length = n := by
  induction n <;> simp_all [horizontal]
lemma vertical_pos (n) : ∀ c ∈ vertical n, 0 < c := by
  induction n with
  | zero => simp [vertical]
  | succ n ih =>
    intro c hc
    simp only [vertical,List.mem_cons] at hc
    rcases hc with rfl|rfl|hc
    · exact rho_pos
    · exact inv_pos.mpr rho_pos
    · exact ih _ hc
lemma horizontal_pos (n) : ∀ c ∈ horizontal n, 0 < c := by
  induction n <;> simp_all [horizontal]

lemma detect {v : ℂ} (h : v ≠ 0) : ∃ φ : ℂ →+ ℝ, φ v ≠ 0 := by
  by_cases hr : v.re = 0
  · refine ⟨Complex.imAddGroupHom, fun he => h (Complex.ext ?_ ?_)⟩
    · exact hr
    · exact he
  · exact ⟨Complex.reAddGroupHom,hr⟩

lemma apply_vertical (φ : ℂ →+ ℝ) (u : Field) (x y z t : ℤ) (k : ℕ) :
    applyRoots (vertical k) (fun l => φ (u (x,y,l+z))) t =
    φ ((B^[k] u) (x,y,t+z+k)) := by
  induction k generalizing u z with
  | zero => simp [vertical,applyRoots]
  | succ n ih =>
    have he : D rho⁻¹ (D rho (fun l => φ (u (x,y,l+z)))) =
        fun l => φ (B u (x,y,l+(z+1))) := by
      funext l
      simp only [D,B,show l+1+z+1=l+1+1+z by omega,
        show l+1+z-1=l+z by omega,show l+(z+1)=l+1+z by omega,map_sub,map_add]
      have hm (v : ℂ) : φ (6*v) = 6*φ v := by
        simpa only [nsmul_eq_mul,Nat.cast_ofNat] using map_nsmul φ 6 v
      rw [hm]
      linear_combination φ (u (x,y,l+z)) * (inv_mul_cancel₀ rho_pos.ne') -
        φ (u (x,y,l+1+z)) * rho_eq
    rw [vertical,applyRoots,applyRoots,he,ih,Function.iterate_succ_apply]
    rw [show t+(z+1)+(n:ℤ)=t+z+((n+1:ℕ):ℤ) by omega]

lemma apply_horizontal (φ : ℂ →+ ℝ) (u : Field) (b z t : ℤ) (k : ℕ) :
    applyRoots (horizontal k) (fun j => (-1:ℝ)^j * φ (u (j+b,j,z))) t =
    (-1:ℝ)^t * φ ((F^[k] u) (t+b,t,z)) := by
  induction k generalizing u with
  | zero => rfl
  | succ n ih =>
    have he : D 1 (fun j : ℤ => (-1:ℝ)^j * φ (u (j+b,j,z))) =
        fun j : ℤ => (-1:ℝ)^j * φ (F u (j+b,j,z)) := by
      funext j
      simp only [D,F,map_add,zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0),zpow_one,
        show j+1+b=j+b+1 by omega]
      ring
    rw [horizontal,applyRoots,he,ih,Function.iterate_succ_apply]

theorem column_zeros {k : ℕ} {u : Field} {x y z₀ a b : ℤ}
    (ha : a ≤ z₀) (hb : z₀ ≤ b) (hne : u (x,y,z₀) ≠ 0)
    (h : ∀ z, a+k ≤ z → z ≤ b-k → (B^[k] u) (x,y,z) = 0)
    (S : Finset ℤ) (hS : ∀ z ∈ S, a ≤ z ∧ z ≤ b ∧ u (x,y,z) = 0) :
    S.card < 2*k := by
  obtain ⟨φ,hφ⟩ := detect hne
  rw [← vertical_length]
  apply zero_count (vertical k) (vertical_pos k) (f:=fun l => φ (u (x,y,l))) _ ha hb hφ S
  · intro t ht
    obtain ⟨h₁,h₂,h₃⟩ := hS t ht
    exact ⟨h₁,h₂,by simp [h₃]⟩
  · intro t h₁ h₂
    rw [vertical_length] at h₂
    have he := apply_vertical φ u x y 0 t k
    simp only [add_zero] at he
    rw [he,h _ (by omega) (by omega),map_zero]

theorem row_zeros {k : ℕ} {u : Field} {j₀ z d a b : ℤ}
    (ha : a ≤ j₀) (hb : j₀ ≤ b) (hne : u (j₀+d,j₀,z) ≠ 0)
    (h : ∀ j, a ≤ j → j ≤ b-k → (F^[k] u) (j+d,j,z) = 0)
    (S : Finset ℤ) (hS : ∀ j ∈ S, a ≤ j ∧ j ≤ b ∧ u (j+d,j,z) = 0) :
    S.card < k := by
  obtain ⟨φ,hφ⟩ := detect hne
  rw [← horizontal_length k]
  apply zero_count (horizontal k) (horizontal_pos k)
    (f:=fun j => (-1:ℝ)^j * φ (u (j+d,j,z))) _ ha hb
    (mul_ne_zero (zpow_ne_zero _ (by norm_num)) hφ) S
  · intro t ht
    obtain ⟨h₁,h₂,h₃⟩ := hS t ht
    exact ⟨h₁,h₂,by simp [h₃]⟩
  · intro t h₁ h₂
    rw [horizontal_length] at h₂
    rw [apply_horizontal,h _ h₁ h₂,map_zero,mul_zero]

end
end Lines
end Sparse3D
