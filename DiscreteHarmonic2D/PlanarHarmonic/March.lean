import PlanarHarmonic.Transport

/-! A centered second difference controls the ordinary first difference
even when the characteristic cosine is close to minus one. -/
noncomputable section
namespace PlanarHarmonic.Packet
open Real Critical
set_option maxHeartbeats 1100000

def march (z : Point) (n : ℕ) : Point := z + ((2*(n:ℤ)),0)

theorem march_add (z : Point) (n : ℕ) : march z (n+1) = march z n + e₁ + e₁ := by
  ext <;> simp [march,e₁]
  ring

theorem march_rad (z : Point) (n : ℕ) : rad (march z n) ≤ rad z + 2*n := by
  apply (rad_add _ _).trans
  simp [rad]
  omega

theorem march_bound {g : Field} {E : ℝ} (he : 0 ≤ E) {z : Point} (n : ℕ)
    (h : ∀ k < n, |drift (drift g) (march z k+e₁)| ≤ E) :
    |drift g (march z n) - drift g z| ≤ 2*n*E ∧
    |g (march z n-e₁)-g (z-e₁)-2*n*drift g z| ≤ 2*(n:ℝ)^2*E := by
  induction n with
  | zero => simp [march,show ((0,0):Point) = 0 from rfl]
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun k hk => h k (by omega))
    have h₃ := h n (by omega)
    rw [abs_le] at h₁ h₂ h₃
    rw [march_add,Nat.cast_add_one]
    simp only [drift,add_sub_cancel_right] at *
    constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem mem_of_rad {r : ℕ} {z : Point} (h : rad z ≤ r) : z ∈ square r := by
  rw [mem_square];unfold rad at h;omega

def Bound (g : Field) (r : ℕ) (M : ℝ) := ∀ z, rad z ≤ r → |g z| ≤ M

theorem drift_bound {g : Field} {X t M : ℝ} {r : ℕ}
    (hx : X^2+t^2=1) (hx' : |X| ≤ 1) (ht : 0 < t) (ht' : t ≤ 1)
    (hm : 0 ≤ M) (hr : 16 ≤ t*r)
    (hg : Bound g r M) (hc : Bound (err e₁ X g) r (t^2*M)) :
    Bound (drift g) (r/2) (16*t*M) := by
  let n := ⌈1/t⌉₊
  have hl : 1 ≤ t*n := by rw [mul_comm,←div_le_iff₀ ht]; exact Nat.le_ceil _
  have hu : t*n ≤ 2 := by
    have hn : (n:ℝ) < 1/t+1 := Nat.ceil_lt_add_one (by positivity)
    have h : t*(1/t) = 1 := by field_simp
    linarith only [h,ht',mul_lt_mul_of_pos_left hn ht]
  have hr' : 8*n ≤ r := by
    exact_mod_cast (show 8*(n:ℝ) ≤ r by apply (mul_le_mul_iff_right₀ ht).mp;linarith)
  have hn : 0 < n := by by_contra! h; rw [show n=0 by omega] at hl;norm_num at hl
  intro z hz
  have hs : ∀ k < n, |drift (drift g) (march z k+e₁)| ≤ 3*t^2*M := by
    intro k hk
    let y := march z k+e₁
    have hv : rad y + 1 ≤ r := by
      have h := rad_add (march z k) e₁
      rw [show rad e₁=1 by rfl] at h
      unfold y
      have := march_rad z k
      omega
    have hy : rad (y+e₁) ≤ r := (rad_add _ _).trans hv
    have hy' : rad (y-e₁) ≤ r := (rad_sub _ _).trans hv
    have h := (drift_control hx hx' (hc y (by omega)) (hc _ hy) (hc _ hy')).2
    have h' : |t^2*g y| ≤ t^2*M := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hg y (by omega)) (sq_nonneg _)
    change |drift (drift g) y| ≤ _
    rw [abs_le] at h h' ⊢
    constructor <;> linarith
  have hb := (march_bound (by positivity) n hs).2
  have hg₁ := hg (z-e₁) ((rad_sub _ _).trans (by rw [show rad e₁=1 by rfl]; omega))
  have hg₂ := hg (march z n-e₁) ((rad_sub _ _).trans
    (by rw [show rad e₁=1 by rfl]; have := march_rad z n; omega))
  have hc' : |2*n*drift g z| ≤ 26*M := by
    have hq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith : 0 ≤ t*n) hu 2) hm
    rw [abs_le] at hb hg₁ hg₂ ⊢
    constructor <;> linarith only [hb,hg₁,hg₂,hq]
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*(n:ℝ))] at hc'
  apply (mul_le_mul_iff_right₀ (show 0 < 2*(n:ℝ) by positivity)).mp
  linarith only [hc',hm,mul_le_mul_of_nonneg_right hl hm]

end PlanarHarmonic.Packet
