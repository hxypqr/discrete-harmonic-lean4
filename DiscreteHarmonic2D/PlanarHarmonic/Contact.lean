import PlanarHarmonic.Main

/-! # Parabolic contacts and quantitative control of their centers

We use the squared distance to an integer center rather than a real
tilt parameter. All maxima are taken on finite subsets of the lattice.
-/
noncomputable section
namespace PlanarHarmonic
open Real Finset

def dot (d h : Point) : ℝ := (d.1:ℝ)*h.1 + (d.2:ℝ)*h.2

def Touch (v : Field) (s : ℕ) (p : ℝ) (c y : Point) : Prop :=
  y ∈ square (512*s) ∧ 0 < |v y| ∧
    ∀ w ∈ square (512*s), |v w| ≤ |v y| *
      exp (p/(32*s) * (radiusSq (w-c) - radiusSq (y-c)))

def InRange (s : ℕ) (c y : Point) : Prop :=
  s ≤ 16*rad (y-c) ∧ rad (y-c) ≤ 128*s

/-- Quantitative lower witnesses in each direction. The displacement and
the value are tested at a single contact. -/
def Spreads (v : Field) (s : ℕ) (p : ℝ) (K L : ℕ) (c y : Point) : Prop :=
  ∀ d : Point, ∃ w ∈ square (512*s),
    4*(L:ℝ)*rad d ≤ dot d (w-y) ∧
    |v y| * exp (p/(32*s) *
      (radiusSq (w-c) - radiusSq (y-c) - K*(L:ℝ)^2)) ≤ |v w|

private theorem peak_score {v : Field} {p m : ℝ} {s : ℕ}
    (hp : 0 < p) (hm : 0 < m) (hs : 0 < s)
    (h : ∃ x, rad x ≤ s ∧ m*exp (p/4*s) < |v x|)
    {c : Point} (hc : c ∈ square (s/64)) :
    ∃ x ∈ square (512*s), m*exp (p/8*s) < |v x| *exp (-(p/(32*s)*radiusSq (x-c))) := by
  obtain ⟨x,hx,ht⟩ := h
  rw [mem_square] at hc
  refine ⟨x,(mem_square _ _).mpr (by unfold rad at hx;omega),?_⟩
  have hx' : rad (x-c) ≤ 2*s := (rad_sub x c).trans (by unfold rad;unfold rad at hx;omega)
  have h₁ : (rad (x-c):ℝ) ≤ 2*(s:ℝ) := by exact_mod_cast hx'
  have h₂ : radiusSq (x-c) ≤ 4*(s:ℝ)^2 := by nlinarith [(compare_rad (x-c)).1]
  have h₃ : p/(32*s)*radiusSq (x-c) ≤ p/8*s := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left h₂ hp.le]
  rw [exp_neg,←div_eq_mul_inv,lt_div_iff₀ (exp_pos _),mul_assoc,←exp_add]
  refine lt_of_le_of_lt ?_ ht
  gcongr
  linarith

theorem select_contact {v : Field} {p m : ℝ} {s : ℕ}
    (hp : 0 < p) (hm : 0 < m) (hs : 0 < s)
    (hen : ∀ x ∈ square (512*s), |v x| ≤ m*exp (p*rad x))
    (h : ∃ x, rad x ≤ s ∧ m*exp (p/4*s) < |v x|)
    {c : Point} (hc : c ∈ square (s/64)) :
    ∃ y, Touch v s p c y ∧ InRange s c y := by
  let f : Field := fun z => |v z| *exp (-(p/(32*s)*radiusSq (z-c)))
  obtain ⟨x,hx,hh⟩ := peak_score hp hm hs h hc
  obtain ⟨y,hy,hmax⟩ := Finset.exists_max_image (square (512*s)) f ⟨x,hx⟩
  have hv : m*exp (p/8*s) < f y := lt_of_lt_of_le hh (hmax x hx)
  have he : m*exp (p/8*s + p/(32*s)*radiusSq (y-c)) < |v y| := by
    unfold f at hv
    rw [exp_neg,←div_eq_mul_inv,lt_div_iff₀ (exp_pos _),mul_assoc,←exp_add] at hv
    exact hv
  refine ⟨y,⟨hy,lt_trans (by positivity) he,?_⟩,?_⟩
  · intro w hw
    have ht := hmax w hw
    unfold f at ht
    rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_assoc,←exp_add] at ht
    rw [mul_sub,sub_eq_neg_add]
    exact ht
  · have hlt := exp_lt_exp.mp (lt_of_mul_lt_mul_left (he.trans_le (hen y hy)) hm.le)
    have h₁ : 4*(s:ℝ)^2 + radiusSq (y-c) < 32*(s:ℝ)*rad y := by
      field_simp at hlt
      nlinarith
    have h₂ := (compare_rad (y-c)).2
    rw [mem_square] at hc
    have hc' : 32*rad c ≤ s := by unfold rad; omega
    have hr : rad y ≤ rad (y-c)+rad c :=
      (show rad y = rad (y-c+c) by rw [sub_add_cancel]).trans_le (rad_add _ _)
    have h₃ : 32*(rad y:ℝ) ≤ 32*(rad (y-c):ℝ)+s := by
      exact_mod_cast (by omega : 32*rad y ≤ 32*rad (y-c)+s)
    have ha := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) s)
    have low : (s:ℝ) ≤ 16*(rad (y-c):ℝ) := by
      by_contra! hbad
      nlinarith [mul_le_mul_of_nonneg_left hbad.le (Nat.cast_nonneg (α:=ℝ) s)]
    have high : (rad (y-c):ℝ) ≤ 128*(s:ℝ) := by
      by_contra! hbad
      nlinarith [mul_le_mul_of_nonneg_left hbad.le (Nat.cast_nonneg (α:=ℝ) (rad (y-c))),
        mul_le_mul_of_nonneg_left hbad.le (Nat.cast_nonneg (α:=ℝ) s)]
    exact ⟨by exact_mod_cast low, by exact_mod_cast high⟩

private theorem dot_le (x y : Point) : dot x y ≤ (rad x:ℝ)*rad y := by
  have H (a b : ℤ) : (a:ℝ)*b ≤ (a.natAbs:ℝ)*b.natAbs := by
    have hh (n : ℤ) : (n.natAbs:ℝ) = |(n:ℝ)| := by
      rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    rw [hh a,hh b,←abs_mul]
    exact le_abs_self _
  unfold dot rad
  push_cast
  nlinarith only [H x.1 y.1, H x.2 y.2,
    show 0 ≤ (x.1.natAbs:ℝ)*y.2.natAbs by positivity,
    show 0 ≤ (x.2.natAbs:ℝ)*y.1.natAbs by positivity]

theorem close_centers {v : Field} {p : ℝ} {s K L : ℕ} {c c' y y' : Point}
    (hp : 0 < p) (hs : 0 < s) (hl : 0 < L)
    (hy : Touch v s p c y) (hy' : Touch v s p c' y')
    (hw : Spreads v s p K L c y) (hne : rad (y'-y) ≤ 2*L) :
    rad (c'-c) ≤ K*L := by
  obtain ⟨w,h₁,h₂,h₃⟩ := hw (c'-c)
  have h₄ := hy'.2.2 w h₁
  have h₅ := hy.2.2 y' hy'.1
  have ht := h₃.trans (h₄.trans (mul_le_mul_of_nonneg_right h₅ (exp_pos _).le))
  rw [mul_assoc,←exp_add,←mul_add] at ht
  have hh := le_of_mul_le_mul_left (exp_le_exp.mp (le_of_mul_le_mul_left ht hy.2.1))
    (by positivity : 0 < p/(32*s))
  have he : 2*dot (c'-c) (w-y) ≤ 2*dot (c'-c) (y'-y) + K*(L:ℝ)^2 := by
    unfold radiusSq at hh
    unfold dot
    simp only [Prod.fst_sub, Prod.snd_sub, Int.cast_sub] at hh ⊢
    linarith only [hh]
  have hlow : (rad (y'-y):ℝ) ≤ 2*(L:ℝ) := by exact_mod_cast hne
  have hd := (dot_le (c'-c) (y'-y)).trans
    (mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg _))
  have hl' : (0:ℝ) < L := by exact_mod_cast hl
  have hm : (rad (c'-c):ℝ) ≤ (K:ℝ)*L := by
    apply le_of_mul_le_mul_right _ hl'
    nlinarith only [he,hd,h₂,show 0 ≤ (rad (c'-c):ℝ)*L by positivity]
  exact_mod_cast hm

end PlanarHarmonic
