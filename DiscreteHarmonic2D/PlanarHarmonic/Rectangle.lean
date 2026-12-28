import PlanarHarmonic.Scalar

/-! From rectangular sums to a pointwise scalar error, using only projections
of the two real components onto directions in the plane. -/
noncomputable section
namespace PlanarHarmonic.Packet
open Real Characters Critical Filter Finset
set_option maxHeartbeats 1200000

def amp (g : Field) (t : ℝ) (z : Point) := |g z| + |drift g z/t|

def stepCost (g : Field) (t α : ℝ) (h z : Point) :=
  |g (z+h)-(cos α*g z+sin α*(drift g z/t))| +
  |drift g (z+h)/t-(cos α*(drift g z/t)-sin α*g z)|

theorem cost_nonneg (g : Field) (t α : ℝ) (h z : Point) :
    0 ≤ stepCost g t α h z := by unfold stepCost;positivity

theorem ray {g : Field} {t α : ℝ} {z h : Point} (β : ℝ) (n : ℕ) :
    |g z*cos β + drift g z/t*sin β| ≤ amp g t (z+n • h) +
      2*∑ i ∈ range n, stepCost g t α h (z+i • h) := by
  induction n generalizing z β with
  | zero =>
    simp only [zero_smul,add_zero,range_zero,sum_empty,mul_zero]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
      (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _))
  | succ n ih =>
    have hh := ih (z:=z+h) (β-α)
    have hc := project (θ:=α) (β:=β) (x:=g z) (y:=drift g z/t)
      (X:=g (z+h)) (Y:=drift g (z+h)/t) (M:=stepCost g t α h z)
      (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
    rw [abs_sub_comm] at hc
    have hv := (abs_sub_abs_le_abs_sub _ _).trans hc
    rw [sum_range_succ',succ_nsmul,zero_smul,add_zero]
    simp only [succ_nsmul,←add_assoc,add_right_comm z _ h]
    linarith only [hh,hv]

theorem ray_average (g : Field) (t α : ℝ) (z h : Point) (β : ℝ) (r : ℕ) :
    r * |g z*cos β + drift g z/t*sin β| ≤
      ∑ i ∈ range r, (amp g t (z+i • h) + 2*r*stepCost g t α h (z+i • h)) := by
  have hu (i : ℕ) (hi : i ∈ range r) :
      |g z*cos β + drift g z/t*sin β| ≤ amp g t (z+i • h) +
        2*∑ j ∈ range r, stepCost g t α h (z+j • h) := by
    apply (ray (α:=α) β i).trans
    gcongr
    · exact fun j _ _ => cost_nonneg _ _ _ _ _
    · exact (mem_range.mp hi).le
  have hh := sum_le_sum hu
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum] at hh ⊢
  linarith only [hh]

def column (g : Field) (t ψ : ℝ) (r : ℕ) (z : Point) :=
  ∑ i ∈ range r, (amp g t (z+i • e₂) + 2*r*stepCost g t ψ e₂ (z+i • e₂))

theorem vertical_sum (g : Field) (t ψ : ℝ) (r : ℕ) (z : Point) :
    r*amp g t z ≤ 2*column g t ψ r z := by
  have h₁ : r*|g z| ≤ column g t ψ r z := by simpa [column] using ray_average g t ψ z e₂ 0 r
  have h₂ : r*|drift g z/t| ≤ column g t ψ r z := by
    simpa [column] using ray_average g t ψ z e₂ (π/2) r
  unfold amp;linarith

theorem cost_horizontal {g : Field} {θ : ℝ} (ht : 0 < |sin θ|) (z : Point) :
    |sin θ| * stepCost g (sin θ) θ e₁ z ≤
      2*amp (err e₁ (cos θ) g) (sin θ) z + amp (err e₁ (cos θ) g) (sin θ) (z+e₁) := by
  have h := abs_pos.mp ht
  have he : drift g (z+e₁)/sin θ - (cos θ*(drift g z/sin θ)-sin θ*g z) =
      (err e₁ (cos θ) g (z+e₁) + cos θ*err e₁ (cos θ) g z)/sin θ := by
    rw [show cos θ*(drift g z/sin θ)-sin θ*g z = (cos θ*drift g z-(sin θ)^2*g z)/sin θ by field_simp,
      ←sub_div]
    congr 1
    simp only [drift,err,add_sub_cancel_right]
    linear_combination g z*(cos_sq_add_sin_sq θ)
  have hf : g (z+e₁)-(cos θ*g z+sin θ*(drift g z/sin θ)) = err e₁ (cos θ) g z := by
    rw [mul_div_cancel₀ _ h];unfold drift err;ring
  unfold stepCost amp
  rw [he,hf,mul_add,abs_div,mul_div_cancel₀ _ ht.ne']
  have h₁ := abs_add_le (err e₁ (cos θ) g (z+e₁)) (cos θ*err e₁ (cos θ) g z)
  rw [abs_mul] at h₁
  linarith only [h₁,mul_le_of_le_one_left (abs_nonneg (err e₁ (cos θ) g z)) (abs_cos_le_one θ),
    mul_le_of_le_one_left (abs_nonneg (err e₁ (cos θ) g z)) (abs_sin_le_one θ),
    abs_nonneg (drift (err e₁ (cos θ) g) z/sin θ),
    abs_nonneg (drift (err e₁ (cos θ) g) (z+e₁)/sin θ)]


def rectangle (g : Field) (t ψ : ℝ) (r : ℕ) (z : Point) :=
  ∑ i ∈ range r, column g t ψ r (z+i • e₁)

theorem pointwise {g : Field} {θ : ℝ} (ht : 0 < |sin θ|) (ψ : ℝ) (r : ℕ) (z : Point) :
    |sin θ| *r*(r*|g z|) ≤
      2*|sin θ| *rectangle g (sin θ) ψ r z +
      4*r*(2*rectangle (err e₁ (cos θ) g) (sin θ) ψ r z +
          rectangle (err e₁ (cos θ) g) (sin θ) ψ r (z+e₁)) := by
  let t := sin θ
  let f := err e₁ (cos θ) g
  have h (i : ℕ) (_hi : i ∈ range r) :
      |t| *r*(amp g t (z+i • e₁)+2*r*stepCost g t θ e₁ (z+i • e₁)) ≤
      2*|t| *column g t ψ r (z+i • e₁) +
      4*r*(2*column f t ψ r (z+i • e₁)+column f t ψ r (z+e₁+i • e₁)) := by
    rw [add_right_comm z e₁]
    have h₁ := vertical_sum g t ψ r (z+i • e₁)
    have h₂ := vertical_sum f t ψ r (z+i • e₁)
    have h₃ := vertical_sum f t ψ r (z+i • e₁+e₁)
    have h₄ : |t| *stepCost g t θ e₁ (z+i • e₁) ≤
        2*amp f t (z+i • e₁)+amp f t (z+i • e₁+e₁) := cost_horizontal ht _
    linarith only [mul_le_mul_of_nonneg_left h₁ (abs_nonneg t),
      mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) r),
      mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) r),
      mul_le_mul_of_nonneg_left h₄ (sq_nonneg (r:ℝ))]
  have hh := sum_le_sum h
  have hy := ray_average g t θ z e₁ 0 r
  rw [cos_zero,sin_zero,mul_one,mul_zero,add_zero] at hy
  simp only [sum_add_distrib,←mul_sum] at hh hy
  exact (mul_le_mul_of_nonneg_left hy (show 0 ≤ |t| *r by positivity)).trans hh

def Integrated (D t ψ M : ℝ) (r : ℕ) (z : Point) (g : Field) (X : ℝ) : Prop :=
  rectangle g t ψ r z ≤ D*|t| *M*r ∧
  rectangle (err e₁ X g) t ψ r z ≤ D*|t|^2*M ∧
  rectangle (err e₁ X g) t ψ r (z+e₁) ≤ D*|t|^2*M

theorem Integrated.estimate {D θ ψ M : ℝ} {r : ℕ} {z : Point} {g : Field}
    (h : Integrated D (sin θ) ψ M r z g (cos θ)) (ht : 0 < |sin θ|) (hr : 0 < r) :
    |g z| ≤ |sin θ| * (14*D*M/r) := by
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_right₀ (show 0 < |sin θ| *r by positivity)).mp
  linarith only [pointwise (g:=g) ht ψ r z,
    mul_le_mul_of_nonneg_left h.1 ht.le,
    mul_le_mul_of_nonneg_left h.2.1 (Nat.cast_nonneg (α:=ℝ) r),
    mul_le_mul_of_nonneg_left h.2.2 (Nat.cast_nonneg (α:=ℝ) r)]


def IntegratedEstimate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 16 ≤ D ∧ ∀ u b θ ψ : ℝ, |u| ≤ |b| →
    |u|+|b| ≤ 1120 → Regular ε u b → Mode u b θ ψ →
    ∀ (r : ℕ) (M : ℝ) (g : Field), D ≤ |sin θ| *r → 0 ≤ M →
    Equation u b g → Bound g (4*r) M → ∀ z, rad z ≤ 2*r →
    Integrated D (sin θ) ψ M (r/4) z (err e₁ (cos θ) g) (cos θ) ∧
    Integrated D (sin θ) ψ M (r/4) z (err e₂ (cos ψ) g) (cos θ)

theorem IntegratedEstimate.scalar (h : IntegratedEstimate) : ScalarEstimate := by
  intro ε hε
  obtain ⟨D,hD,hd⟩ := h ε hε
  refine ⟨112*D,by linarith,?_⟩
  intro u b θ ψ h₁ h₂ h₃ h₄ r M g hr hm he hg
  have hr₀ : 8 ≤ r := by
    have hs := mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) r) (abs_sin_le_one θ)
    exact_mod_cast (by linarith : (8:ℝ) ≤ r)
  have hq : 0 < r/4 := by omega
  have ht : 0 < |sin θ| := pos_of_mul_pos_left (by linarith : 0 < |sin θ| *r) (by positivity)
  have ha := hd u b θ ψ h₁ h₂ h₃ h₄ r M g (by linarith) hm he hg
  have hv : 14*D*M/(↑(r/4):ℝ) ≤ 112*D*M/r := by
    have hr' : 0 < r := by omega
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hq' : (r:ℝ) ≤ 8*↑(r/4) := by exact_mod_cast (by omega : r ≤ 8*(r/4))
    linarith only [mul_le_mul_of_nonneg_left hq' (mul_nonneg (by linarith : 0 ≤ D) hm)]
  have hv' := mul_le_mul_of_nonneg_left hv ht.le
  exact ⟨fun z hz => ((ha z hz).1.estimate ht hq).trans hv',
    fun z hz => ((ha z hz).2.estimate ht hq).trans hv'⟩

theorem planar_of_integrated (hf : IntegratedEstimate) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : Field, Harmonic u →
      (¬Constant u → (∀ a b : ℝ, a ≤ b →
        c ≤ limsup (fun n => min (Density n (fun z => u z < a))
          (Density n (fun z => b < u z))) atTop) ∧
        (∃ R : ℕ → ℕ, StrictMono R ∧ ∀ j : ℕ, Both u (-(j:ℝ)) j c (R j))) ∧
      ((∀ᶠ n in atTop, Many (1-c/2) n (fun x => 0 ≤ u x)) → Constant u) :=
  planar_of_scalar hf.scalar

end PlanarHarmonic.Packet
