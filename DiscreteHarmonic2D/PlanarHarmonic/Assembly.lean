import PlanarHarmonic.Iterate
import PlanarHarmonic.Collar
import PlanarHarmonic.RectTotal

/-! Pass from the local bounds to the three rectangular estimates.
The only enlargement used before taking two differences is r/2. -/
noncomputable section
namespace PlanarHarmonic.Packet
open Real Characters Critical Finset Filter
set_option maxHeartbeats 1200000

variable {r : ℕ} {M u b θ ψ U C K : ℝ} {g : Field}

theorem square_mass (hg : Bound g (4*r) M) (hr : 1 ≤ r)
    {s : ℕ} (hs : s ≤ 4*r) : sqMass g s ≤ (9*r*M)^2 := by
  have hcard : ((diamond s).card:ℝ) ≤ (9*(r:ℝ))^2 := by
    have he : (diamond s).card ≤ (9*r)^2 := by
      refine (card_filter_le _ _).trans ?_
      rw [card_square]
      exact Nat.pow_le_pow_left (by omega) _
    exact_mod_cast he
  calc
    _ ≤ ∑ _ ∈ diamond s, M^2 := by
      apply sum_le_sum
      intro z hz
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hg z (((mem_diamond z s).mp hz).trans hs)) _
    _ = ((diamond s).card:ℝ)*M^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_pow (9 * (r:ℝ)) M]
      exact mul_le_mul_of_nonneg_right hcard (sq_nonneg M)

lemma first_mass (hg : Bound g (4*r) M) (hr : 1000 ≤ r)
    {f : Field} (h : ∀ s : ℕ, sqMass f s ≤ (K*|sin θ|/r)^2 * sqMass g (s+r/20)) :
    sqMass f (3*r+r/2+r/20) ≤ (9*K*|sin θ| *M)^2 := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  refine (h _).trans ((mul_le_mul_of_nonneg_left
    (square_mass hg (by omega) (by omega)) (sq_nonneg _)).trans_eq ?_)
  rw [← mul_pow]
  congr 1
  field_simp

lemma lower_mass {g : Field} (h : sqMass g (3*r+r/2+r/20) ≤ U^2) :
    sqMass g (3*r+r/2) ≤ U^2 := by
  apply le_trans _ h
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  intro x hx
  rw [mem_diamond] at hx ⊢
  omega

lemma rise (hk : 1 ≤ K) (hc : 1 ≤ C) (hm : 0 ≤ M) (hr : 1000 ≤ r)
    {D : ℝ} (hd : 9*C*K^2 ≤ D) :
    C * (↑(r/4:ℕ) : ℝ) * (9*K*|sin θ| *M) ≤ D*|sin θ| *M*↑(r/4:ℕ) ∧
    C * (↑(r/4:ℕ) : ℝ) * (K*|sin θ|/r * (9*K*|sin θ| *M)) ≤ D*|sin θ|^2*M := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hC : 0 < C := by linarith
  have hK : 0 < K := by linarith
  have hq : (↑(r/4:ℕ):ℝ) ≤ (r:ℝ) := by exact_mod_cast Nat.div_le_self r 4
  constructor
  · have hD : 9*C*K ≤ D := le_trans
      (mul_le_mul_of_nonneg_left (show K ≤ K^2 by nlinarith) (by positivity)) hd
    calc
      _ = 9*C*K*|sin θ| *M*↑(r/4:ℕ) := by ring
      _ ≤ _ := by gcongr
  · calc
      _ ≤ C * r * (K*|sin θ|/r * (9*K*|sin θ| *M)) := by gcongr
      _ = 9*C*K^2*|sin θ|^2*M := by field_simp
      _ ≤ _ := by gcongr

/-- Both the once- and twice-differenced packets fit inside the original bound. -/
theorem integrated : IntegratedEstimate := by
  intro ε hε
  obtain ⟨K,hk,collars⟩ := collar_exists hε
  obtain ⟨C,hc,total⟩ := rect_total hk
  let D := max 1000 (9*C*K^2)
  have hd : 9*C*K^2 ≤ D := le_max_right _ _
  have hd' : 1000 ≤ D := le_max_left _ _
  refine ⟨D,by linarith,?_⟩
  intro u b θ ψ ho hu hreg hmode r M g hd'' hm he hg z hz
  have htr := hd'.trans hd''
  have hr : 1000 ≤ r := by
    have h₀ := htr.trans (mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) r) (abs_sin_le_one θ))
    exact_mod_cast h₀
  have ht : 0 < |sin θ| := pos_of_mul_pos_left (by linarith : 0 < |sin θ| *r) (by positivity)
  have hl := collars u b θ ψ ho hu hreg hmode r htr
  have hk' : 0 < K := by linarith
  have hh {f : Field} (hf : Equation u b f)
      (hs' : ∀ s : ℕ, sqMass f s ≤ (K*|sin θ|/r)^2 * sqMass g (s+r/20)) :
      Integrated D (sin θ) ψ M (r/4) z f (cos θ) := by
    let V := 9*K*|sin θ| *M
    have hv : 0 ≤ V := by unfold V; positivity
    have hf' : sqMass f (3*r+r/2+r/20) ≤ V^2 := first_mass hg hr hs'
    have hw : sqMass (err e₁ (cos θ) f) (3*r+r/2) ≤ (K*|sin θ|/r * V)^2 := by
      rw [mul_pow]
      exact (hl.first f hf _).trans (mul_le_mul_of_nonneg_left hf' (sq_nonneg _))
    have he' := err_eq hf e₁ (cos θ)
    have hest {z' : Point} (hz' : rad z' ≤ 2*r+1) :
        rectangle (err e₁ (cos θ) f) (sin θ) ψ (r/4) z' ≤ D*|sin θ|^2*M := by
      have hv' : 0 ≤ K*|sin θ|/r * V := by positivity
      exact (total ht hr hv' hu hmode he' (iterate hl hr he' hw) hz').trans
        (rise (θ := θ) hk hc hm hr hd).2
    have h₁ : rad e₁ = 1 := by decide
    exact ⟨(total ht hr hv hu hmode hf (iterate hl hr hf (lower_mass hf'))
      (by omega : rad z ≤ 2*r+1)).trans (rise (θ := θ) hk hc hm hr hd).1,
        hest (by omega),hest ((rad_add z e₁).trans (by omega))⟩
  exact ⟨hh (err_eq he _ _) (hl.first g he),hh (err_eq he _ _) (hl.second g he)⟩

theorem planar :
    ∃ c : ℝ, 0 < c ∧ ∀ u : Field, Harmonic u →
      (¬Constant u → (∀ a b : ℝ, a ≤ b →
        c ≤ limsup (fun n => min (Density n (fun z => u z < a))
          (Density n (fun z => b < u z))) atTop) ∧
        (∃ R : ℕ → ℕ, StrictMono R ∧ ∀ j : ℕ, Both u (-(j:ℝ)) j c (R j))) ∧
      ((∀ᶠ n in atTop, Many (1-c/2) n (fun x => 0 ≤ u x)) → Constant u) :=
  planar_of_integrated integrated

end PlanarHarmonic.Packet
