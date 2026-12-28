import PlanarHarmonic.Scalar

/-! Compact discrete cutoffs with a quantitatively controlled second difference. -/
noncomputable section
namespace PlanarHarmonic.Coercivity
open Real
set_option maxHeartbeats 950000

def ramp (x : ℝ) := max x 0
def spline (x : ℝ) := ((ramp x)^2-2*(ramp (x-1))^2+(ramp (x-2))^2)/2
def slope (x : ℝ) := ramp x-2*ramp (x-1)+ramp (x-2)

theorem ramp_bound (x h : ℝ) :
    0 ≤ (ramp (x+h))^2-(ramp x)^2-2*ramp x*h ∧
      (ramp (x+h))^2-(ramp x)^2-2*ramp x*h ≤ h^2 := by
  unfold ramp
  rcases le_total x 0 with hx|hx <;> rcases le_total (x+h) 0 with hy|hy
  · rw [max_eq_right hx,max_eq_right hy];constructor <;> nlinarith
  · rw [max_eq_right hx,max_eq_left hy];constructor <;> nlinarith
  · rw [max_eq_left hx,max_eq_right hy];constructor <;> nlinarith [sq_nonneg (x+h)]
  · rw [max_eq_left hx,max_eq_left hy];constructor <;> nlinarith [sq_nonneg h]

theorem spline_low {x : ℝ} (hx : x ≤ 0) : spline x=0 ∧ slope x=0 := by
  unfold spline slope ramp
  rw [max_eq_right hx,max_eq_right (show x-1≤0 by linarith),max_eq_right (show x-2≤0 by linarith)]
  norm_num

theorem spline_high {x : ℝ} (hx : 2 ≤ x) : spline x=1 ∧ slope x=0 := by
  unfold spline slope ramp
  rw [max_eq_left (show 0≤x by linarith),max_eq_left (show 0≤x-1 by linarith),
    max_eq_left (show 0≤x-2 by linarith)]
  constructor <;> ring

theorem spline_range (x : ℝ) : 0 ≤ spline x ∧ spline x ≤ 1 ∧ |slope x| ≤ 1 := by
  rcases le_total x 0 with h|h
  · simp [(spline_low h).1,(spline_low h).2]
  rcases le_total 2 x with k|k
  · simp [(spline_high k).1,(spline_high k).2]
  unfold spline slope ramp
  rw [max_eq_left h,max_eq_right (show x-2 ≤ 0 by linarith),abs_le]
  rcases le_total x 1 with t|t
  · rw [max_eq_right (show x-1 ≤ 0 by linarith)];constructor
    · nlinarith [sq_nonneg x]
    · exact ⟨by nlinarith,by constructor <;> linarith⟩
  · rw [max_eq_left (show 0 ≤ x-1 by linarith)]
    exact ⟨by nlinarith,by nlinarith [sq_nonneg (x-2)],by constructor <;> linarith⟩

theorem spline_taylor (x h : ℝ) :
    |spline (x+h)-spline x-slope x*h| ≤ 2*h^2 := by
  have h₀ := ramp_bound x h
  have h₁ := ramp_bound (x-1) h
  have h₂ := ramp_bound (x-2) h
  rw [sub_add_eq_add_sub] at h₁ h₂
  unfold spline slope
  rw [abs_le]
  constructor <;> linarith

theorem spline_step {x d h : ℝ} (hh : |h| ≤ d) (hd : d ≤ 1) :
    |spline (x+h)-spline x| ≤ 3*d ∧
    |spline (x+h)+spline (x-h)-2*spline x| ≤ 4*d^2 := by
  have hp := spline_taylor x h
  have hm := spline_taylor x (-h)
  rw [←sub_eq_add_neg,neg_sq,mul_neg] at hm
  have hs : |slope x*h| ≤ d := by
    rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg _) (spline_range x).2.2).trans hh
  have hq : h^2 ≤ d^2 := by rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) hh _
  have hr : d^2 ≤ d := by nlinarith [(abs_nonneg h).trans hh]
  rw [abs_le] at hp hm hs
  constructor <;> rw [abs_le] <;> constructor <;> linarith

def Axis (h : Point) := h=e₁ ∨ h=e₂ ∨ h= -e₁ ∨ h= -e₂

structure Smooth (d K : ℝ) (f : Field) : Prop where
  range : ∀ z, 0 ≤ f z ∧ f z ≤ 1
  first : ∀ z h, Axis h → |f (z+h)-f z| ≤ K*d
  second : ∀ z h, Axis h → |f (z+h)+f (z-h)-2*f z| ≤ K*d^2

theorem Axis.neg {h : Point} (hh : Axis h) : Axis (-h) := by
  unfold Axis at *
  rcases hh with rfl|rfl|rfl|rfl <;> simp

theorem Smooth.mul {d K : ℝ} {f g : Field} (hf : Smooth d K f) (hg : Smooth d K g)
    (hd : 0 ≤ d) : Smooth d (2*K+2*K^2) (f*g) := by
  have hf' (z : Point) : |f z| ≤ 1 := by rw [abs_of_nonneg (hf.range z).1];exact (hf.range z).2
  have hg' (z : Point) : |g z| ≤ 1 := by rw [abs_of_nonneg (hg.range z).1];exact (hg.range z).2
  constructor
  · intro z;exact ⟨mul_nonneg (hf.range z).1 (hg.range z).1,
      mul_le_one₀ (hf.range z).2 (hg.range z).1 (hg.range z).2⟩
  · intro z h hh
    have h₁ := mul_le_of_le_one_right (abs_nonneg (f (z+h)-f z)) (hg' z)
    have h₂ := mul_le_of_le_one_right (abs_nonneg (g (z+h)-g z)) (hf' (z+h))
    rw [←abs_mul] at h₁ h₂
    have ha := (abs_add_le _ _).trans (add_le_add (h₁.trans (hf.first z h hh)) (h₂.trans (hg.first z h hh)))
    simp only [Pi.mul_apply]
    rw [show f (z+h)*g (z+h)-f z*g z=(f (z+h)-f z)*g z+(g (z+h)-g z)*f (z+h) by ring]
    linarith only [ha,mul_nonneg (sq_nonneg K) hd]
  · intro z h hh
    have aux (v : Point) (hv : Axis v) :
        |(f (z+v)-f z)*(g (z+v)-g z)| ≤ K^2*d^2 := by
      rw [abs_mul,←mul_pow,sq]
      exact mul_le_mul (hf.first z v hv) (hg.first z v hv) (abs_nonneg _)
        ((abs_nonneg _).trans (hf.first z v hv))
    have h₁ := mul_le_of_le_one_right (abs_nonneg (f (z+h)+f (z-h)-2*f z)) (hg' z)
    have h₂ := mul_le_of_le_one_right (abs_nonneg (g (z+h)+g (z-h)-2*g z)) (hf' z)
    rw [←abs_mul] at h₁ h₂
    have hp := aux h hh
    have hm := aux (-h) hh.neg
    rw [←sub_eq_add_neg] at hm
    have ha := h₁.trans (hf.second z h hh)
    have hb := h₂.trans (hg.second z h hh)
    rw [abs_le] at ha hb hp hm
    simp only [Pi.mul_apply]
    rw [abs_le]
    constructor <;> linarith only [ha,hb,hp,hm]


def wall (a b R d : ℝ) (z : Point) :=
  spline ((R-(a*z.1+b*z.2))*d)

theorem wall_smooth {a b d : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (R : ℝ) : Smooth d 4 (wall a b R d) := by
  have aux (z h : Point) (hh : Axis h) :
      |wall a b R d (z+h)-wall a b R d z| ≤ 3*d ∧
      |wall a b R d (z+h)+wall a b R d (z-h)-2*wall a b R d z| ≤ 4*d^2 := by
    let v := -(a*h.1+b*h.2)*d
    have hv : |v| ≤ d := by
      unfold v
      rw [abs_mul,abs_neg,abs_of_nonneg hd]
      apply mul_le_of_le_one_left hd
      rcases hh with rfl|rfl|rfl|rfl <;> simp [e₁,e₂,ha,hb]
    let x := (R-(a*z.1+b*z.2))*d
    have h₁ : wall a b R d (z+h) = spline (x+v) := by
      unfold wall x v
      simp only [Prod.fst_add,Prod.snd_add,Int.cast_add];congr 1;ring
    have h₂ : wall a b R d (z-h) = spline (x-v) := by
      unfold wall x v
      simp only [Prod.fst_sub,Prod.snd_sub,Int.cast_sub];congr 1;ring
    rw [h₁,h₂]
    exact spline_step hv hd'
  exact ⟨fun z => ⟨(spline_range _).1,(spline_range _).2.1⟩,
    fun z h hh => (aux z h hh).1.trans (by linarith),fun z h hh => (aux z h hh).2⟩

theorem cutoff_exists (r n : ℕ) (hn : 0 < n) :
    ∃ χ : Field, Smooth (1/(n:ℝ)) 3280 χ ∧
      (∀ z, rad z ≤ r → χ z = 1) ∧ (∀ z, r+2*n ≤ rad z → χ z = 0) := by
  let R := (r:ℝ)+2*n
  let d := 1/(n:ℝ)
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  have hd : 0 ≤ d := by unfold d; positivity
  have hd' : d ≤ 1 := by
    unfold d;rw [div_le_iff₀ hp,one_mul];exact_mod_cast hn
  have h₁ := wall_smooth (a:=1) (b:=1) (by norm_num) (by norm_num) hd hd' R
  have h₂ := wall_smooth (a:=1) (b:= -1) (by norm_num) (by norm_num) hd hd' R
  have h₃ := wall_smooth (a:= -1) (b:=1) (by norm_num) (by norm_num) hd hd' R
  have h₄ := wall_smooth (a:= -1) (b:= -1) (by norm_num) (by norm_num) hd hd' R
  have h := (h₁.mul h₂ hd).mul (h₃.mul h₄ hd) hd
  norm_num at h
  refine ⟨_,h,?_,?_⟩
  · intro z hz
    have hi : |(z.1:ℝ)| + |(z.2:ℝ)| ≤ r := by
      rw [←Int.cast_abs,←Int.cast_abs,←Int.natCast_natAbs,←Int.natCast_natAbs,
        Int.cast_natCast,Int.cast_natCast]
      unfold rad at hz;exact_mod_cast hz
    have hv {v : ℝ} (hh : v ≤ r) : spline ((R-v)*d) = 1 := by
      apply (spline_high _).1
      unfold d R;rw [←div_eq_mul_one_div,le_div_iff₀ hp];linarith
    simp only [Pi.mul_apply,wall,one_mul,neg_one_mul]
    rw [hv (v:=(z.1:ℝ)+z.2) (by linarith [le_abs_self (z.1:ℝ),le_abs_self (z.2:ℝ)]),
      hv (v:=(z.1:ℝ)+ -(z.2:ℝ)) (by linarith [le_abs_self (z.1:ℝ),neg_le_abs (z.2:ℝ)]),
      hv (v:= -(z.1:ℝ)+z.2) (by linarith [neg_le_abs (z.1:ℝ),le_abs_self (z.2:ℝ)]),
      hv (v:= -(z.1:ℝ)+ -(z.2:ℝ)) (by linarith [neg_le_abs (z.1:ℝ),neg_le_abs (z.2:ℝ)])]
    norm_num
  · intro z hz
    have hi : R ≤ |(z.1:ℝ)| + |(z.2:ℝ)| := by
      unfold R
      rw [←Int.cast_abs,←Int.cast_abs,←Int.natCast_natAbs,←Int.natCast_natAbs,
        Int.cast_natCast,Int.cast_natCast]
      unfold rad at hz;exact_mod_cast hz
    have hv {v : ℝ} (hh : R ≤ v) : spline ((R-v)*d) = 0 :=
      (spline_low (mul_nonpos_of_nonpos_of_nonneg (by linarith) hd)).1
    simp only [Pi.mul_apply,wall,one_mul,neg_one_mul]
    rcases le_total 0 (z.1:ℝ) with hx|hx <;> rcases le_total 0 (z.2:ℝ) with hy|hy
    · rw [abs_of_nonneg hx,abs_of_nonneg hy] at hi;rw [hv hi];ring
    · rw [abs_of_nonneg hx,abs_of_nonpos hy] at hi;rw [hv hi];ring
    · rw [abs_of_nonpos hx,abs_of_nonneg hy] at hi;rw [hv hi];ring
    · rw [abs_of_nonpos hx,abs_of_nonpos hy] at hi;rw [hv hi];ring

end PlanarHarmonic.Coercivity
