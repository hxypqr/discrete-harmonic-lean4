import PlanarHarmonic.Scalar

/-! A real-space sum of squares for the tilted lattice operator. -/
noncomputable section
namespace PlanarHarmonic.Coercivity
open Finset Real Characters
set_option maxHeartbeats 2600000

def Supported (R : ℕ) (f : Field) := ∀ z, R < rad z → f z = 0

theorem shift {R : ℕ} {g : Field} (h : Point) (h₁ : Supported R g)
    (h₂ : Supported R (fun z => g (z+h))) :
    ∑ z ∈ diamond R, g (z+h) = ∑ z ∈ diamond R, g z := by
  have H (f : Field) (hf : Supported R f) :
      ∑' z, f z = ∑ z ∈ diamond R, f z :=
    tsum_eq_sum (fun z hz => hf z (lt_of_not_ge (fun hn => hz ((mem_diamond _ _).mpr hn))))
  rw [←H _ h₂,←H _ h₁]
  exact (Equiv.addRight h).tsum_eq g

theorem pair_shift {R : ℕ} {f : Field} (hf : Supported R f)
    (i j k l : Point) (hi : rad i ≤ 2) (hk : rad k ≤ 2) (he : i+l=k+j) :
    ∑ z ∈ diamond (R+2), (f (z+i)*f (z+j)-f (z+k)*f (z+l)) = 0 := by
  have H (a b : Point) (ha : rad a ≤ 2) :
      Supported (R+2) (fun z => f (z+a)*f (z+b)) := by
    intro z hz
    have h := rad_sub (z+a) a
    rw [add_sub_cancel_right] at h
    dsimp only
    rw [hf _ (by omega : R < rad (z+a)),zero_mul]
  let g := fun z : Point => f (z+k)*f (z+l)
  have h : (fun z => g (z+(i-k))) = (fun z => f (z+i)*f (z+j)) := by
    funext z
    unfold g
    rw [add_assoc,sub_add_cancel,add_assoc,sub_add_eq_add_sub,he,add_sub_cancel_left]
  have hs := shift (i-k) (H k l hk) (show Supported _ (fun z => g (z+(i-k))) by rw [h];exact H i j hi)
  change ∑ z ∈ diamond (R+2), g (z+(i-k)) = _ at hs
  rw [h] at hs
  rw [sum_sub_distrib,sub_eq_zero];exact hs

def symm (A B m x X y Y : ℝ) := A*((x+X)/2)+B*((y+Y)/2)-2*m
def skew (S T x X y Y : ℝ) := S*((x-X)/2)+T*((y-Y)/2)
def distMode (A B m x X y Y : ℝ) := (x+X)/2-(y+Y)/2-(A-B)*m
def corner (a b m x y z : ℝ) := a*(m+z)-b*(x+y)

theorem square_parameters (u v : ℝ) :
    2*cosh ((u-v)/2)^2 = 1+cosh u*cosh v-sinh u*sinh v ∧
    2*cosh ((u+v)/2)^2 = 1+cosh u*cosh v+sinh u*sinh v ∧
    2*cosh ((u-v)/2)*cosh ((u+v)/2) = cosh u+cosh v := by
  have h (x : ℝ) : 2*cosh (x/2)^2 = 1+cosh x := by
    have ht := cosh_two_mul (x/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht
    linarith [cosh_sq_sub_sinh_sq (x/2)]
  have hu := cosh_add ((u-v)/2) ((u+v)/2)
  have hv := cosh_sub ((u+v)/2) ((u-v)/2)
  rw [show (u-v)/2+(u+v)/2=u by ring] at hu
  rw [show (u+v)/2-(u-v)/2=v by ring] at hv
  exact ⟨by linarith [h (u-v),cosh_sub u v],by linarith [h (u+v),cosh_add u v],
    by linarith⟩

theorem identity1 {R : ℕ} {f : Field} (hf : Supported R f) {A B S T a b : ℝ}
    (p : Tilt A B S T) (ha : 2*a^2=1+A*B-S*T) (hb : 2*b^2=1+A*B+S*T) (hc : 2*a*b=A+B)
    :
    ∑ w ∈ diamond (R+2), 4*((symm A B (f (w+0)) (f (w+e₁)) (f (w+(-e₁))) (f (w+e₂)) (f (w+(-e₂)))+skew S T (f (w+e₁)) (f (w+(-e₁))) (f (w+e₂)) (f (w+(-e₂))))^2-(distMode A B (f (w+0)) (f (w+e₁)) (f (w+(-e₁))) (f (w+e₂)) (f (w+(-e₂))))^2-(corner a b (f (w+0)) (f (w+e₁)) (f (w+e₂)) (f (w+(e₁+e₂))))^2) = 0 := by
  have he (m x X y Y z : ℝ) :
      4*((symm A B m x X y Y+skew S T x X y Y)^2-(distMode A B m x X y Y)^2-(corner a b m x y z)^2) =
        (A^2 + 2*A*S + S^2 - 4*b^2 - 1)*(x*x-m*m) +
        (A^2 - 2*A*S + S^2 - 1)*(X*X-m*m) +
        (B^2 + 2*B*T + T^2 - 4*b^2 - 1)*(y*y-m*m) +
        (B^2 - 2*B*T + T^2 - 1)*(Y*Y-m*m) +
        (-4*a^2)*(z*z-m*m) +
        (-4*A - 4*B + 8*S)*(X*m-m*x) +
        (-4*A - 4*B + 8*T)*(Y*m-m*y) +
        (2*A*B - 2*A*T + 2*B*S - 2*S*T + 2)*(Y*x-m*z) +
        (2*A*B + 2*A*T - 2*B*S - 2*S*T + 2)*(X*y-m*z) +
        (2*A*B - 2*A*T - 2*B*S + 2*S*T + 2)*(X*Y-y*x) +
        (8*a*b)*(x*z-m*y) +
        (8*a*b)*(y*z-m*x) := by
    unfold symm skew distMode corner
    linear_combination 2*(X*x-m^2)*p.l + 2*(Y*y-m^2)*p.r -
      4*(m^2+m*z)*ha - 4*(m^2+x*y)*hb + 8*(m*x+m*y)*hc
  have hh0 := pair_shift hf e₁ e₁ 0 0 (by decide) (by decide) (by decide)
  have hh1 := pair_shift hf (-e₁) (-e₁) 0 0 (by decide) (by decide) (by decide)
  have hh2 := pair_shift hf e₂ e₂ 0 0 (by decide) (by decide) (by decide)
  have hh3 := pair_shift hf (-e₂) (-e₂) 0 0 (by decide) (by decide) (by decide)
  have hh4 := pair_shift hf (e₁+e₂) (e₁+e₂) 0 0 (by decide) (by decide) (by decide)
  have hh5 := pair_shift hf (-e₁) 0 0 e₁ (by decide) (by decide) (by decide)
  have hh6 := pair_shift hf (-e₂) 0 0 e₂ (by decide) (by decide) (by decide)
  have hh7 := pair_shift hf (-e₂) e₁ 0 (e₁+e₂) (by decide) (by decide) (by decide)
  have hh8 := pair_shift hf (-e₁) e₂ 0 (e₁+e₂) (by decide) (by decide) (by decide)
  have hh9 := pair_shift hf (-e₁) (-e₂) e₂ e₁ (by decide) (by decide) (by decide)
  have hh10 := pair_shift hf e₁ (e₁+e₂) 0 e₂ (by decide) (by decide) (by decide)
  have hh11 := pair_shift hf e₂ (e₁+e₂) 0 e₁ (by decide) (by decide) (by decide)
  simp only [he]
  simp only [sum_add_distrib,←mul_sum,hh0,hh1,hh2,hh3,hh4,hh5,hh6,hh7,hh8,hh9,hh10,hh11,mul_zero]
  norm_num

theorem identity2 {R : ℕ} {f : Field} (hf : Supported R f) {A B S T  : ℝ}
    :
    ∑ w ∈ diamond (R+2), 4*((symm A B (f (w+0)) (f (w+e₁)) (f (w+(-e₁))) (f (w+e₂)) (f (w+(-e₂)))+skew S T (f (w+e₁)) (f (w+(-e₁))) (f (w+e₂)) (f (w+(-e₂))))^2-(symm A B (f (w+0)) (f (w+e₁)) (f (w+(-e₁))) (f (w+e₂)) (f (w+(-e₂))))^2-(skew S T (f (w+e₁)) (f (w+(-e₁))) (f (w+e₂)) (f (w+(-e₂))))^2) = 0 := by
  have he (m x X y Y  : ℝ) :
      4*((symm A B m x X y Y+skew S T x X y Y)^2-(symm A B m x X y Y)^2-(skew S T x X y Y)^2) =
        (2*A*S)*(x*x-m*m) +
        (-2*A*S)*(X*X-m*m) +
        (2*B*T)*(y*y-m*m) +
        (-2*B*T)*(Y*Y-m*m) +
        (8*S)*(X*m-m*x) +
        (8*T)*(Y*m-m*y) +
        (2*A*T - 2*B*S)*(X*y-Y*x) +
        (-2*A*T - 2*B*S)*(X*Y-y*x) := by
    unfold symm skew
    ring
  have hh0 := pair_shift hf e₁ e₁ 0 0 (by decide) (by decide) (by decide)
  have hh1 := pair_shift hf (-e₁) (-e₁) 0 0 (by decide) (by decide) (by decide)
  have hh2 := pair_shift hf e₂ e₂ 0 0 (by decide) (by decide) (by decide)
  have hh3 := pair_shift hf (-e₂) (-e₂) 0 0 (by decide) (by decide) (by decide)
  have hh5 := pair_shift hf (-e₁) 0 0 e₁ (by decide) (by decide) (by decide)
  have hh6 := pair_shift hf (-e₂) 0 0 e₂ (by decide) (by decide) (by decide)
  have hh8 := pair_shift hf (-e₁) e₂ (-e₂) e₁ (by decide) (by decide) (by decide)
  have hh9 := pair_shift hf (-e₁) (-e₂) e₂ e₁ (by decide) (by decide) (by decide)
  simp only [he]
  simp only [sum_add_distrib,←mul_sum,hh0,hh1,hh2,hh3,hh5,hh6,hh8,hh9,mul_zero]
  norm_num

end PlanarHarmonic.Coercivity
