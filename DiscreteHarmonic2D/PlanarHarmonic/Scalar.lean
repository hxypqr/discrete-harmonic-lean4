import PlanarHarmonic.March
import PlanarHarmonic.Mode

/-! A scalar interior estimate suffices for the entire planar theorem. -/
noncomputable section
namespace PlanarHarmonic.Packet
open Real Characters Critical Filter
set_option maxHeartbeats 1400000

/-- Both centered sums are compared with the corresponding cosine.
No modulation, phase choice, or differentiated estimate is assumed. -/
def Interior (D u b θ ψ : ℝ) : Prop :=
  ∀ (r : ℕ) (M : ℝ) (g : Field), D ≤ |sin θ| * r → 0 ≤ M →
    Equation u b g → Bound g (4*r) M →
    Bound (err e₁ (cos θ) g) (2*r) (|sin θ| * (D*M/r)) ∧
    Bound (err e₂ (cos ψ) g) (2*r) (|sin θ| * (D*M/r))

def ScalarEstimate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 16 ≤ D ∧ ∀ u b θ ψ : ℝ, |u| ≤ |b| →
    |u|+|b| ≤ 1120 → Regular ε u b → Mode u b θ ψ → Interior D u b θ ψ

theorem Bound.weaken {g : Field} {r s : ℕ} {M N : ℝ} (h : Bound g r M)
    (hr : s ≤ r) (hm : M ≤ N) : Bound g s N := fun z hz => (h z (hz.trans hr)).trans hm

theorem Interior.frozen {u b θ ψ D M H : ℝ} {g : Field} {r L : ℕ}
    (hi : Interior D u b θ ψ) (hd : 16 ≤ D) (ht : D ≤ |sin θ| *r)
    (hm : 0 ≤ M) (hu : cosh u ≤ H) (hb : cosh b ≤ H) (hz : Mode u b θ ψ)
    (he : Equation u b g) (hg : |g 0|=1) (hf : Bound g (16*r) M)
    (hl : 28*L ≤ r) (hk : 56*(L:ℝ)*((3+2*H)*(16*(D*M/r))) ≤ 1/100) :
    Frozen g u b L := by
  have hr : 0 < r := by by_contra! h;rw [show r=0 by omega] at ht;norm_num at ht;linarith
  have hp : 0 < |sin θ| := pos_of_mul_pos_left (by linarith : 0 < |sin θ| *r) (by positivity)
  have hH : 0 < H := (cosh_pos _).trans_le hu
  have hD : 0 < D := by linarith
  have hwide := (hi (4*r) M g (by push_cast;linarith) hm he
    (hf.weaken (by omega) le_rfl)).1
  have hs : |sin θ| * (D*M/((4*r:ℕ):ℝ)) ≤ |sin θ|^2*M := by
    push_cast
    apply (mul_le_mul_of_nonneg_left _ hp.le).trans_eq (show |sin θ| * (|sin θ| *M) =
      |sin θ|^2*M by ring)
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right ht hm,mul_nonneg hD.le hm]
  have hdg := drift_bound (g:=g) (X:=cos θ) (t:=|sin θ|) (r:=8*r)
    (by rw [sq_abs];exact hz.1.circle₁) (abs_cos_le_one θ) hp (abs_sin_le_one θ)
    hm (by push_cast;linarith) (hf.weaken (by omega) le_rfl) (hwide.weaken (by omega) hs)
  obtain ⟨hx,hy⟩ := hi r M g ht hm he (hf.weaken (by omega) le_rfl)
  obtain ⟨hx',hy'⟩ := hi r (16*|sin θ| *M) (drift g) ht (by positivity) (drift_eq he)
    (hdg.weaken (by omega) le_rfl)
  let W := 16*(D*M/r)
  have hw : D*M/r ≤ W := by unfold W;linarith [show 0 ≤ D*M/r by positivity]
  have hw' : D*(16*|sin θ| *M)/r = |sin θ| * W := by unfold W;ring
  rw [hw'] at hx' hy'
  have hw'' := mul_le_mul_of_nonneg_left hw hp.le
  apply propagate hg hz.1 (by positivity) hk
  intro z hs
  have hh : rad z ≤ r := hs.trans hl
  refine controlled_step he hz.1 hp hz.2.2 hz.2.1 hu hb (by positivity)
    ((hx z (by omega)).trans hw'') ?_ ?_ ((hy z (by omega)).trans hw'') (hx' z (by omega)) (hy' z (by omega))
  · exact (hx _ ((rad_add _ _).trans (by rw [show rad e₁=1 by rfl];omega))).trans hw''
  · exact (hx _ ((rad_sub _ _).trans (by rw [show rad e₁=1 by rfl];omega))).trans hw''


theorem ScalarEstimate.bounded (ha : ScalarEstimate) : BoundedPacket := by
  intro ε hε
  obtain ⟨D,hd,h⟩ := ha ε hε
  let H := cosh 1120
  let M := exp (1/16)
  let δ := √(cosh ε-1)
  have hp : 0 < H := cosh_pos _
  have hm : 0 < M := exp_pos _
  have hD : 0 < D := by linarith
  have hδ : 0 < δ := Real.sqrt_pos.mpr (sub_pos.mpr (one_lt_cosh.mpr hε.ne'))
  obtain ⟨C,hC⟩ := exists_nat_gt (max 896 (max (128*H*D/δ)
    (5600*32*((3+2*H)*(16*(D*M))))))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hC
  obtain ⟨h₂,h₃⟩ := max_lt_iff.mp h₂
  rw [div_lt_iff₀ hδ] at h₂
  have hc : 896 ≤ C := by exact_mod_cast h₁.le
  refine ⟨C,by omega,?_⟩
  intro R u b g hr hs ht hreg he h₀ hg
  revert hs ht hreg he h₀ hg
  refine ordered (ε:=ε) ?_ u b g
  intro v a f ho hq ht hreg he h₀ hg
  obtain ⟨θ,ψ,hz⟩ := choose_mode hε hreg ho
  have hv : cosh v ≤ H := cosh_le_cosh.mpr (by
    rw [abs_of_pos (by norm_num : (0:ℝ)<1120)];linarith [abs_nonneg a])
  have hu : cosh a ≤ H := cosh_le_cosh.mpr (by
    rw [abs_of_pos (by norm_num : (0:ℝ)<1120)];linarith [abs_nonneg v])
  let r := R/16
  have hr₁ : 16*r ≤ R := Nat.mul_div_le _ _
  have hr₂ : R ≤ 32*r := by unfold r;omega
  have hr₃ : 0 < r := by unfold r;omega
  have hr' : (R:ℝ) ≤ 32*r := by exact_mod_cast hr₂
  have ht₁ := lower_frequency hε hreg ht hz.1
  rw [max_eq_left hz.2.1] at ht₁
  change (|v|+|a|)*δ ≤ 4*H*|sin θ| at ht₁
  have hs : D ≤ |sin θ| *r := by
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [h₂,mul_le_mul_of_nonneg_left hq hδ.le,
      mul_le_mul_of_nonneg_right ht₁ (Nat.cast_nonneg (α:=ℝ) R),
      mul_le_mul_of_nonneg_left hr' (by positivity : 0 ≤ H*|sin θ|)]
  have hl : C*(R/C) ≤ R := Nat.mul_div_le _ _
  have h₄ : 28*(R/C) ≤ r := by
    have := Nat.mul_le_mul_right (R/C) hc
    omega
  refine (h v a θ ψ ho ht hreg hz).frozen hd hs hm.le hv hu hz he h₀
    (fun z hzt => hg z (mem_of_rad (hzt.trans hr₁))) h₄ ?_
  have hl' : (C:ℝ)*(↑(R/C):ℝ) ≤ R := by exact_mod_cast hl
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [hl',hr',mul_le_mul_of_nonneg_right h₃.le
    (Nat.cast_nonneg (α:=ℝ) (R/C))]

theorem planar_of_scalar (hf : ScalarEstimate) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : Field, Harmonic u →
      (¬Constant u → (∀ a b : ℝ, a ≤ b →
        c ≤ limsup (fun n => min (Density n (fun z => u z < a))
          (Density n (fun z => b < u z))) atTop) ∧
        (∃ R : ℕ → ℕ, StrictMono R ∧ ∀ j : ℕ, Both u (-(j:ℝ)) j c (R j))) ∧
      ((∀ᶠ n in atTop, Many (1-c/2) n (fun x => 0 ≤ u x)) → Constant u) :=
  planar_of_bounded_packet hf.bounded

end PlanarHarmonic.Packet
