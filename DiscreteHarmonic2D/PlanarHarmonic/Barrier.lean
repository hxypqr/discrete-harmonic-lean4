import PlanarHarmonic.Gradient

/-! # A rational lattice barrier
The bump has positive discrete Laplacian outside an explicit diamond.
This transports information from a high plateau to the center.
-/
noncomputable section
namespace PlanarHarmonic

private lemma reciprocal {d a : ℝ} (hd : 0 < d) (hp : 0 < d+2*a) (hm : 0 < d-2*a) :
    2/d + 8*a^2/d^3 ≤ 1/(d+2*a) + 1/(d-2*a) := by
  field_simp
  nlinarith only [show 0 ≤ a^4 by positivity]

private lemma barrier_ineq {a b t : ℝ} (ht : 1 ≤ t) (hr : 8*t ≤ a^2+b^2) :
    4 / (t+a^2+b^2) <
      1 / (t+(a+1)^2+b^2) + 1 / (t+(a-1)^2+b^2)
      + 1 / (t+a^2+(b+1)^2) + 1 / (t+a^2+(b-1)^2) := by
  let d := t + a^2 + b^2 + 1
  have hd : 0 < d := by unfold d; nlinarith
  have ha := reciprocal (a:=a) hd (by unfold d; nlinarith [sq_nonneg (a+1)])
    (by unfold d; nlinarith [sq_nonneg (a-1)])
  have hb := reciprocal (a:=b) hd (by unfold d; nlinarith [sq_nonneg (b+1)])
    (by unfold d; nlinarith [sq_nonneg (b-1)])
  rw [show t+(a+1)^2+b^2=d+2*a by unfold d;ring,
      show t+(a-1)^2+b^2=d-2*a by unfold d;ring,
      show t+a^2+(b+1)^2=d+2*b by unfold d;ring,
      show t+a^2+(b-1)^2=d-2*b by unfold d;ring, add_assoc (_+_) _ _]
  refine lt_of_lt_of_le ?_ (add_le_add ha hb)
  have h : 0 < t+a^2+b^2 := by nlinarith
  have he : (t+a^2+b^2+1)^2 < 2*(a^2+b^2)*(t+a^2+b^2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ a^2+b^2+8*t by nlinarith),
      mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ a^2+b^2 by positivity),
      mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ t by linarith)]
  field_simp
  unfold d
  linarith

def radiusSq (x : Point) := (x.1:ℝ)^2 + (x.2:ℝ)^2

lemma compare_rad (x : Point) :
    radiusSq x ≤ (rad x:ℝ)^2 ∧ (rad x:ℝ)^2 ≤ 2*radiusSq x := by
  have hx : (x.1.natAbs:ℝ)^2 = (x.1:ℝ)^2 := by
    rw [←Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
  have hy : (x.2.natAbs:ℝ)^2 = (x.2:ℝ)^2 := by
    rw [←Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
  rw [radiusSq,rad,Nat.cast_add,←hx,←hy]
  constructor
  · nlinarith [show (0:ℝ) ≤ x.1.natAbs * (x.2.natAbs:ℝ) by positivity]
  · nlinarith [sq_nonneg ((x.1.natAbs:ℝ)-x.2.natAbs)]

def bump (r : ℕ) (x : Point) : ℝ := (r:ℝ)^2 * (1/((r:ℝ)^2 + radiusSq x))

lemma bump_le_one {r : ℕ} (hr : 0 < r) (x : Point) : bump r x ≤ 1 := by
  rw [bump,mul_one_div,div_le_iff₀ (by unfold radiusSq; positivity)]
  unfold radiusSq
  nlinarith

theorem strict_bump {r : ℕ} (hr : 0 < r) (x : Point) (hd : 4*r ≤ rad x) :
    4*bump r x < bump r (x+e₁)+bump r (x-e₁)+bump r (x+e₂)+bump r (x-e₂) := by
  have hr' : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hd' : (4:ℝ)*r ≤ rad x := by exact_mod_cast hd
  have H : 8*(r:ℝ)^2 ≤ radiusSq x := by
    nlinarith [(compare_rad x).2]
  have h := mul_lt_mul_of_pos_left (barrier_ineq (by nlinarith : 1 ≤ (r:ℝ)^2) H)
    (by positivity : (0:ℝ) < (r:ℝ)^2)
  simp only [bump,radiusSq,e₁,e₂,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,add_zero,
    sub_zero, Int.cast_add,Int.cast_sub,Int.cast_one,← add_assoc]
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

theorem Harmonic.offset {u : Field} (hu : Harmonic u) (y : Point) :
    Harmonic (fun x => u (y+x)) := by
  intro x
  simpa only [add_assoc,add_sub_assoc] using hu (y+x)

theorem barrier_comparison {v : Field} (hv : Harmonic v)
    {r R : ℕ} (hr : 0 < r) {A B : ℝ} (ha : 0 < A)
    (hinner : ∀ z, rad z < 4*r → A*bump r z ≤ v z + B)
    (houter : ∀ z, rad z = R → A*bump r z ≤ v z + B) :
    ∀ z, rad z ≤ R → A*bump r z ≤ v z + B := by
  intro z hz
  let F : Field := fun x => A*bump r x - v x
  obtain ⟨w,hw,he⟩ := Finset.exists_max_image (diamond R) F
    ⟨z, (mem_diamond _ _).mpr hz⟩
  have hzw := he z ((mem_diamond _ _).mpr hz)
  rw [mem_diamond] at hw
  change A*bump r z - v z ≤ A*bump r w - v w at hzw
  rcases lt_or_eq_of_le hw with hw|hw
  · rcases lt_or_ge (rad w) (4*r) with hd|hd
    · linarith [hinner w hd]
    · have ha₁ := he (w+e₁) ((mem_diamond _ _).mpr ((rad_add _ _).trans
        (by rw [show rad e₁=1 by rfl]; omega)))
      have ha₂ := he (w-e₁) ((mem_diamond _ _).mpr ((rad_sub _ _).trans
        (by rw [show rad e₁=1 by rfl]; omega)))
      have ha₃ := he (w+e₂) ((mem_diamond _ _).mpr ((rad_add _ _).trans
        (by rw [show rad e₂=1 by rfl]; omega)))
      have ha₄ := he (w-e₂) ((mem_diamond _ _).mpr ((rad_sub _ _).trans
        (by rw [show rad e₂=1 by rfl]; omega)))
      dsimp [F] at ha₁ ha₂ ha₃ ha₄
      exfalso
      linarith only [ha₁,ha₂,ha₃,ha₄,hv w,mul_lt_mul_of_pos_left (strict_bump hr w hd) ha]
  · linarith [houter w hw]

private theorem bump_bounds {r S : ℕ} (hr : 0 < r) (hs : 0 < S) (x : Point) :
    (rad x ≤ S*r → 1/(2*(S:ℝ)^2) ≤ bump r x) ∧
    (rad x = 4*(S*r) → bump r x ≤ 1/(8*(S:ℝ)^2)) := by
  have hd : 0 < (r:ℝ)^2+radiusSq x := by unfold radiusSq; positivity
  have hs' : (1:ℝ) ≤ S := by exact_mod_cast hs
  unfold bump
  rw [mul_one_div]
  constructor
  · intro hx
    have hx' : (rad x:ℝ) ≤ (S:ℝ)*r := by exact_mod_cast hx
    rw [div_le_div_iff₀ (by positivity) hd]
    nlinarith [(compare_rad x).1, mul_le_mul_of_nonneg_right
      (by nlinarith : (1:ℝ) ≤ (S:ℝ)^2) (sq_nonneg (r:ℝ))]
  · intro hx
    have hx' : (rad x:ℝ) = 4*((S:ℝ)*r) := by exact_mod_cast hx
    have ht := (compare_rad x).2
    rw [hx'] at ht
    rw [div_le_div_iff₀ hd (by positivity)]
    nlinarith

theorem opposite {u : Field} (hu : Harmonic u) {y : Point} {A : ℝ} (ha : 0 < A)
    {r S : ℕ} (hr : 0 < r) (hs : 0 < S) (hy : rad y ≤ S*r)
    (hplateau : ∀ z, rad z < 4*r → A ≤ u (y+z)) (hzero : u 0 ≤ A/(8*(S:ℝ)^2)) :
    ∃ z, rad z ≤ 5*(S*r) ∧ u z ≤ -(A/(8*(S:ℝ)^2)) := by
  by_contra! hneg
  let q := A/(8*(S:ℝ)^2)
  have hq : 0 < q := by unfold q; positivity
  have hb : ∀ z, rad z ≤ 4*(S*r) → A*bump r z ≤ u (y+z) + 2*q := by
    apply barrier_comparison (hu.offset y) hr ha
    · intro z hz
      linarith [hplateau z hz, mul_le_of_le_one_right ha.le (bump_le_one hr z)]
    · intro z hz
      have h₁ := hneg (y+z) ((rad_add y z).trans (by omega))
      have h₂ : A*bump r z ≤ q := by
        unfold q
        rw [← mul_one_div A]
        exact mul_le_mul_of_nonneg_left ((bump_bounds hr hs z).2 hz) ha.le
      change -q < u (y+z) at h₁
      linarith
  have hy' : rad (-y) ≤ S*r := by simpa only [rad,Prod.fst_neg,Prod.snd_neg,Int.natAbs_neg] using hy
  have h₁ := hb (-y) (by omega)
  rw [add_neg_cancel] at h₁
  have h₂ : 4*q ≤ A*bump r (-y) := by
    have he : 4*q = A*(1/(2*(S:ℝ)^2)) := by unfold q; ring
    rw [he]
    exact mul_le_mul_of_nonneg_left ((bump_bounds hr hs (-y)).1 hy') ha.le
  change u 0 ≤ q at hzero
  linarith

end PlanarHarmonic
