import PlanarHarmonic.BoundedPacket

/-! Stability of a single real mode from estimates on centered sums. -/
noncomputable section
namespace PlanarHarmonic.Packet
open Real Characters Critical
set_option maxHeartbeats 1200000

theorem circle_angle {x t : ℝ} (h : x^2+t^2=1) :
    ∃ θ : ℝ, cos θ = x ∧ sin θ = t := by
  have hx : -1 ≤ x := by nlinarith [sq_nonneg t]
  have hx' : x ≤ 1 := by nlinarith [sq_nonneg t]
  have hs : sin (arccos x) = |t| := by
    rw [sin_arccos,show 1-x^2=t^2 by linarith,sqrt_sq_eq_abs]
  rcases le_total 0 t with ht|ht
  · exact ⟨arccos x,cos_arccos hx hx',hs.trans (abs_of_nonneg ht)⟩
  · exact ⟨-arccos x,by rw [cos_neg,cos_arccos hx hx'],by rw [sin_neg,hs,abs_of_nonpos ht,neg_neg]⟩

theorem combine (a b : ℝ) (ha : |a|=1) :
    ∃ A φ : ℝ, ∀ t, a*cos t + b*sin t = A*cos (φ+t) := by
  let A := √(a^2+b^2)
  have he : A^2 = a^2+b^2 := sq_sqrt (by positivity)
  have hp : A ≠ 0 := by nlinarith [sq_abs a,sq_nonneg b]
  obtain ⟨φ,h₁,h₂⟩ := circle_angle (x:=a/A) (t:=-b/A) (by field_simp;linarith)
  refine ⟨A,φ,?_⟩
  intro t
  rw [cos_add,h₁,h₂];field_simp;ring

def drift (g : Field) (z : Point) := (g (z+e₁)-g (z-e₁))/2

def err (h : Point) (X : ℝ) (g : Field) (z : Point) :=
  (g (z+h)+g (z-h))/2-X*g z

def phase (θ ψ : ℝ) (z : Point) := z.1*θ+z.2*ψ

def Step (g : Field) (t θ ψ M : ℝ) (z h : Point) : Prop :=
  |g (z+h) - (cos (phase θ ψ h)*g z + sin (phase θ ψ h)*(drift g z/t))| ≤ M ∧
  |drift g (z+h)/t - (cos (phase θ ψ h)*(drift g z/t)-sin (phase θ ψ h)*g z)| ≤ M

theorem project {x y X Y θ β M : ℝ} (hx : |X-(cos θ*x+sin θ*y)| ≤ M)
    (hy : |Y-(cos θ*y-sin θ*x)| ≤ M) :
    |(X*cos (β-θ)+Y*sin (β-θ))-(x*cos β+y*sin β)| ≤ 2*M := by
  have h₁ : |(X-(cos θ*x+sin θ*y))*cos (β-θ)| ≤ M := by
    rw [abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans hx
  have h₂ : |(Y-(cos θ*y-sin θ*x))*sin (β-θ)| ≤ M := by
    rw [abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans hy
  have h₃ := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  rw [two_mul]
  refine le_trans (le_of_eq (congrArg abs ?_)) h₃
  rw [cos_sub,sin_sub]
  linear_combination (x*cos β+y*sin β)*(sin_sq_add_cos_sq θ)

theorem propagate {g : Field} {θ ψ M u b : ℝ} {L : ℕ} (h₀ : |g 0| = 1)
    (hz : ZeroAt (cosh u) (cosh b) (sinh u) (sinh b) (cos θ) (sin θ) (cos ψ) (sin ψ))
    (hM : 0 ≤ M) (hL : 56*(L:ℝ)*M ≤ 1/100)
    (hs : ∀ z, rad z ≤ 28*L → ∀ h, h=e₁ ∨ h=e₂ → Step g (sin θ) θ ψ M z h) :
    Frozen g u b L := by
  obtain ⟨A,φ,ha⟩ := combine (g 0) (drift g 0/sin θ) h₀
  refine ⟨θ,ψ,A,φ,hz,?_⟩
  intro p hp
  let f : Field := fun z => g z * cos (phase θ ψ p-phase θ ψ z) +
    (drift g z/sin θ)*sin (phase θ ψ p-phase θ ψ z)
  have hr : rad p ≤ 28*L := by rw [mem_square] at hp; unfold rad; omega
  have hi : |f (0+p)-f 0| ≤ rad p * (2*M) := by
    apply along_path
    intro z hzt h hh
    rw [zero_add]
    have ht := hs z (hzt.trans hr) h hh
    have he : phase θ ψ p-phase θ ψ (z+h) = phase θ ψ p-phase θ ψ z-phase θ ψ h := by
      simp only [phase,Prod.fst_add,Prod.snd_add,Int.cast_add];ring
    unfold f
    rw [he]
    exact project ht.1 ht.2
  have hf : f p = g p := by simp [f]
  have he : f 0 = A*cos (φ+p.1*θ+p.2*ψ) := by
    rw [add_assoc,←ha]
    simp [f,phase]
  rw [zero_add,hf,he] at hi
  exact hi.trans (le_trans (by
    have hj : (rad p:ℝ) ≤ 28*L := by exact_mod_cast hr
    linarith only [mul_le_mul_of_nonneg_right hj hM]) hL)

end PlanarHarmonic.Packet
