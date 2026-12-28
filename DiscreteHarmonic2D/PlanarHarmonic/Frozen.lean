import PlanarHarmonic.Packet
import PlanarHarmonic.Characters

/-! # A single frozen-mode approximation as a sufficient remaining input -/
noncomputable section
namespace PlanarHarmonic.Packet
open Critical Characters Real Filter
set_option maxHeartbeats 1100000

theorem gap_cos {ε u b : ℝ} (he : 0 < ε) (h : |u|+ε < Critical.edge b) :
    cosh u - cosh b ≤ 2 - (cosh ε - 1) := by
  have h' : cosh (|u|+ε) ≤ cosh (Critical.edge b) :=
    cosh_le_cosh.mpr (by rw [abs_of_pos (by positivity : 0 < |u|+ε)]; exact h.le.trans (le_abs_self _))
  rw [cosh_add,Critical.edge,cosh_arcosh (by linarith [one_le_cosh b])] at h'
  have hx : cosh |u| = cosh u := by simp
  rw [hx] at h'
  linarith only [h',mul_nonneg (sub_nonneg.mpr (one_le_cosh u))
      (sub_nonneg.mpr (one_le_cosh ε)),
    mul_nonneg (sinh_nonneg_iff.mpr (abs_nonneg u)) (sinh_nonneg_iff.mpr he.le)]

theorem lower_frequency {ε u b θ ψ : ℝ} (he : 0 < ε) (h : Regular ε u b)
    (hsize : |u|+|b| ≤ 1120)
    (hz : ZeroAt (cosh u) (cosh b) (sinh u) (sinh b) (cos θ) (sin θ) (cos ψ) (sin ψ)) :
    (|u|+|b|)*√(cosh ε-1) ≤ 4*cosh 1120*max |sin θ| |sin ψ| := by
  have h₁ := gap_cos he h.1
  have h₂ := gap_cos he h.2
  have ht : 0 ≤ cosh ε-1 := sub_nonneg.mpr (one_le_cosh ε)
  have hd : cosh ε-1 ≤ 4 - (cosh u-cosh b)^2 := by
    have h₃ : |cosh u-cosh b| ≤ 2-(cosh ε-1) := abs_le.mpr ⟨by linarith, h₁⟩
    nlinarith only [h₃,ht,abs_nonneg (cosh u-cosh b),sq_abs (cosh u-cosh b)]
  obtain ⟨hs,ht'⟩ := hz.sines (of_hyperbolic u b)
  have aux (p x : ℝ) (hx : ((cosh u+cosh b)*x)^2 =
      sinh p^2 * (4-(cosh u-cosh b)^2)) :
      |p| *√(cosh ε-1) ≤ (cosh u+cosh b)*|x| := by
    have hp : |p| ≤ |sinh p| := by rw [abs_sinh]; exact self_le_sinh_iff.mpr (abs_nonneg _)
    apply le_of_sq_le_sq _ (mul_nonneg
      (by linarith [one_le_cosh u,one_le_cosh b]) (abs_nonneg _))
    rw [mul_pow,sq_sqrt ht,mul_pow,sq_abs x,←mul_pow,hx,←sq_abs (sinh p)]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hp 2) hd ht (sq_nonneg _)
  have hc : cosh u + cosh b ≤ 2*cosh 1120 := by
    have hu : cosh u ≤ cosh 1120 := cosh_le_cosh.mpr (by rw [abs_of_pos (by norm_num : (0:ℝ)<1120)];linarith [abs_nonneg b])
    have hb : cosh b ≤ cosh 1120 := cosh_le_cosh.mpr (by rw [abs_of_pos (by norm_num : (0:ℝ)<1120)];linarith [abs_nonneg u])
    linarith
  have hp : 0 ≤ cosh u + cosh b := by linarith [one_le_cosh u,one_le_cosh b]
  have h₄ := (aux b _ hs).trans (mul_le_mul_of_nonneg_left (le_max_left |sin θ| |sin ψ|) hp)
  have h₅ := (aux u _ ht').trans (mul_le_mul_of_nonneg_left (le_max_right |sin θ| |sin ψ|) hp)
  linarith only [h₄,h₅,mul_le_mul_of_nonneg_right hc ((abs_nonneg _).trans (le_max_left |sin θ| |sin ψ|))]

def Frozen (g : Field) (u b : ℝ) (L : ℕ) : Prop :=
  ∃ θ ψ A φ : ℝ, ZeroAt (cosh u) (cosh b) (sinh u) (sinh b)
      (cos θ) (sin θ) (cos ψ) (sin ψ) ∧
    ∀ z ∈ square (14*L), |g z - A*cos (φ+z.1*θ+z.2*ψ)| ≤ 1/100

theorem Frozen.wave {g : Field} {u b ε : ℝ} {L : ℕ} (hf : Frozen g u b L)
    (h₀ : |g 0| = 1) (he : 0 < ε) (h : Regular ε u b) (hsize : |u|+|b| ≤ 1120)
    (hh : 400*cosh 1120 ≤ (|u|+|b|)*√(cosh ε-1)*L) : Wave g L := by
  obtain ⟨θ,ψ,A,φ,hz,ha⟩ := hf
  have hp : 0 < cosh 1120 := by linarith [one_le_cosh 1120]
  have hfreq : 100 ≤ L*max |sin θ| |sin ψ| := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 4*cosh 1120)).mp
    linarith only [hh,mul_le_mul_of_nonneg_right (lower_frequency he h hsize hz)
      (Nat.cast_nonneg (α:=ℝ) L)]
  have hA : 1/2 ≤ |A| := by
    have h0 := ha 0 (by simp)
    simp only [Prod.fst_zero,Prod.snd_zero,Int.cast_zero,zero_mul,add_zero] at h0
    have hb := abs_add_le (g 0 - A*cos φ) (A*cos φ)
    rw [sub_add_cancel,h₀,abs_mul] at hb
    linarith only [h0,hb,mul_le_of_le_one_right (abs_nonneg A) (abs_cos_le_one φ)]
  let t := if A < 0 then π else 0
  have amp (x : ℝ) : |A| * cos (x+t) = A*cos x := by
    unfold t
    split
    · rename_i h'; rw [abs_of_neg h',cos_add_pi];ring
    · rename_i h'; rw [abs_of_nonneg (le_of_not_gt h'),add_zero]
  rcases le_total |sin θ| |sin ψ| with hu|hu
  · rw [max_eq_right hu] at hfreq
    refine ⟨fun i => (0,i),ψ,hfreq,fun i hi => by simpa [rad] using hi.le,?_⟩
    intro z hz'
    refine ⟨|A|,φ+z.1*θ+z.2*ψ+t,hA,?_⟩
    intro i hi
    have hh' := ha (z+(0,(i:ℤ))) (by
      simp only [mem_square,Prod.fst_add,Prod.snd_add,add_zero] at hz' ⊢;omega)
    simp only [Prod.fst_add,Prod.snd_add,add_zero,Int.cast_add,Int.cast_natCast] at hh' ⊢
    rw [add_right_comm _ t,amp,show φ+z.1*θ+z.2*ψ+i*ψ = φ+z.1*θ+(↑z.2+(i:ℝ))*ψ by ring]
    exact hh'
  · rw [max_eq_left hu] at hfreq
    refine ⟨fun i => (i,0),θ,hfreq,fun i hi => by simpa [rad] using hi.le,?_⟩
    intro z hz'
    refine ⟨|A|,φ+z.1*θ+z.2*ψ+t,hA,?_⟩
    intro i hi
    have hh' := ha (z+((i:ℤ),0)) (by
      simp only [mem_square,Prod.fst_add,Prod.snd_add,add_zero] at hz' ⊢;omega)
    simp only [Prod.fst_add,Prod.snd_add,add_zero,Int.cast_add,Int.cast_natCast] at hh' ⊢
    rw [add_right_comm _ t,amp,show φ+z.1*θ+z.2*ψ+i*θ = φ+(↑z.1+(i:ℝ))*θ+z.2*ψ by ring]
    exact hh'

/-- The remaining internal approximation problem. The box L is
chosen before the slopes, the mode parameters may depend on them. -/
def FrozenEstimate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A B : ℕ,
    ∀ (p : ℝ) (s : ℕ), 0 < s → 0 < p → p ≤ 140 → (B:ℝ) ≤ p*s →
      ∃ L : ℕ, 0 < L ∧ 14*L ≤ s ∧ (s:ℝ) ≤ A*p*(L:ℝ)^2 ∧
      ∀ (u b : ℝ) (g : Field), p/256 ≤ |u|+|b| → |u|+|b| ≤ 8*p →
        Regular ε u b → Equation u b g → Critical.Envelope p s g → Frozen g u b L

theorem FrozenEstimate.regular (h : FrozenEstimate) : RegularEstimate := by
  intro ε hε
  obtain ⟨A,B,hf⟩ := h ε hε
  let d := √(cosh ε-1)
  have hd : 0 < d := Real.sqrt_pos.mpr (sub_pos.mpr (one_lt_cosh.mpr hε.ne'))
  let T := 256*(400*cosh 1120)/d
  obtain ⟨C,hC⟩ := exists_nat_gt (A*T^2)
  refine ⟨A,B+C,?_⟩
  intro p s hs hp ht hb
  obtain ⟨L,hL,hl,ha,H⟩ := hf p s hs hp ht
    ((Nat.cast_le.mpr (Nat.le_add_right B C)).trans hb)
  refine ⟨L,hL,hl,ha,?_⟩
  intro u b g h₁ h₂ hr he h₀
  have hPL : T ≤ p*L := by
    apply le_of_sq_le_sq _ (by positivity)
    have hAl : 0 < (A:ℝ) := by
      by_contra! hnp
      have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
      have hf := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hnp hp.le)
        (sq_nonneg (L:ℝ))
      linarith only [hf,ha,hs']
    apply (mul_le_mul_iff_right₀ hAl).mp
    push_cast at hb
    linarith only [hC,hb,Nat.cast_nonneg (α:=ℝ) B,mul_le_mul_of_nonneg_left ha hp.le]
  apply (H u b g h₁ h₂ hr he h₀).wave h₀.1 hε hr (by linarith)
  unfold T at hPL
  rw [div_le_iff₀ hd] at hPL
  change _ ≤ (|u|+|b|)*d*L
  linarith only [hPL,mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ d*L)]

theorem planar_of_frozen (hf : FrozenEstimate) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : Field, Harmonic u →
      (¬Constant u → (∀ a b : ℝ, a ≤ b →
        c ≤ limsup (fun n => min (Density n (fun z => u z < a))
          (Density n (fun z => b < u z))) atTop) ∧
        (∃ R : ℕ → ℕ, StrictMono R ∧ ∀ j : ℕ, Both u (-(j:ℝ)) j c (R j))) ∧
      ((∀ᶠ n in atTop, Many (1-c/2) n (fun x => 0 ≤ u x)) → Constant u) :=
  planar_of_regular hf.regular

end PlanarHarmonic.Packet
