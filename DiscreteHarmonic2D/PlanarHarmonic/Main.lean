import PlanarHarmonic.Global
import PlanarHarmonic.Caps

/-! # Two explicit local inputs suffice for the unrestricted planar result -/
noncomputable section
namespace PlanarHarmonic
open Filter

theorem common_of_local {C d : ℝ} {r₀ B D : ℕ}
    (hC : 0 ≤ C) (hs : ShellBound C r₀) (hd : Detection (2*(C+3)) d B D)
    (hb : 12 ≤ B) (hD : 1 ≤ D) (hd' : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : Field, Harmonic u → ¬Constant u →
      ∀ a b : ℝ, Common u a b c := by
  obtain ⟨c₀,hc₀,hslow⟩ := slow_common B (by omega)
  let c : ℝ := min (1/4096) (min d c₀)
  have hc : 0 < c := by unfold c; positivity
  have hc₁ : c ≤ 1/4096 := min_le_left _ _
  have hc₂ : c ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hc₃ : c ≤ c₀ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c,hc,?_⟩
  intro u hu hne a b
  by_contra hfail
  obtain ⟨M,hM,hen⟩ := finite_type hu hC hs hc₁ hfail
  obtain ⟨N,hN⟩ : ∃ N, Absent u a b c N := by
    unfold Common at hfail; push Not at hfail; exact hfail
  obtain ⟨R₀,hR₀⟩ := peak_at_scale hu hne (by positivity : 0 ≤ 1+|a|+|b|)
  have hp : ∀ᶠ R in atTop, ∃ m : ℝ, NearPeak u R B m := by
    filter_upwards [eventually_ge_atTop (R₀+N+1)] with R hR
    have hr : (0:ℝ) < R := by exact_mod_cast (show 0<R by omega)
    obtain ⟨m,_,hm⟩ := all_slopes hu hd hb hD hc₂ hN (by positivity) hM hen (R:ℝ)⁻¹
      (by positivity)
    obtain ⟨m',hm',hen',hy⟩ := hR₀ R (by omega) ⟨m,hm⟩
    exact ⟨m',peak_location hu hd hb hD hc₂ hN (by linarith)
      (by omega) (by omega) hm'.le hen' hy⟩
  obtain ⟨r,hr,hneg,hpos⟩ := hslow u hu hne hp a b N
  exact hN r hr ⟨hneg.weaken hc₃,hpos.weaken hc₃⟩

/-- The literal density, diagonal sequence and one-sided conclusions. -/
theorem planar_of_local {C d : ℝ} {r₀ B D : ℕ}
    (hC : 0 ≤ C) (hs : ShellBound C r₀) (hd : Detection (2*(C+3)) d B D)
    (hb : 12 ≤ B) (hD : 1 ≤ D) (hd' : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : Field, Harmonic u →
      (¬Constant u → (∀ a b : ℝ, a ≤ b →
        c ≤ limsup (fun n => min (Density n (fun z => u z < a))
          (Density n (fun z => b < u z))) atTop) ∧
        (∃ R : ℕ → ℕ, StrictMono R ∧ ∀ j : ℕ, Both u (-(j:ℝ)) j c (R j))) ∧
      ((∀ᶠ n in atTop, Many (1-c/2) n (fun x => 0 ≤ u x)) → Constant u) := by
  obtain ⟨c,hc,h⟩ := common_of_local hC hs hd hb hD hd'
  exact ⟨c,hc,fun u hu =>
    ⟨fun hne => ⟨fun a b _ => (h u hu hne a b).limsup,
      diagonal (fun a b _ => h u hu hne a b)⟩,
     sparse_one_side (by linarith : c/2 < c) (fun hne => h u hu hne 0 0)⟩⟩

/-- Only the local detection argument is still required. The fixed upper
slope 140 and the other numerical choices are not optimized. -/
theorem planar_of_detection {d : ℝ} {B D : ℕ}
    (hd : Detection 140 d B D)
    (hb : 12 ≤ B) (hD : 1 ≤ D) (hd' : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : Field, Harmonic u →
      (¬Constant u → (∀ a b : ℝ, a ≤ b →
        c ≤ limsup (fun n => min (Density n (fun z => u z < a))
          (Density n (fun z => b < u z))) atTop) ∧
        (∃ R : ℕ → ℕ, StrictMono R ∧ ∀ j : ℕ, Both u (-(j:ℝ)) j c (R j))) ∧
      ((∀ᶠ n in atTop, Many (1-c/2) n (fun x => 0 ≤ u x)) → Constant u) := by
  exact planar_of_local (by norm_num) shell_closed (by norm_num;exact hd) hb hD hd'

theorem sparse_threshold_type {u : Field} (hu : Harmonic u) {a b : ℝ}
    (hs : ¬Common u a b (1/4096)) : ∃ M : ℝ, 0 < M ∧ Envelope u 140 M := by
  have h := finite_type hu (by norm_num) shell_closed le_rfl hs
  norm_num at h
  exact h

end PlanarHarmonic
