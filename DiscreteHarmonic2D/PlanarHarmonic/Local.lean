import PlanarHarmonic.Packing

/-! # Reduction of detection to a one-contact oscillation estimate

The first branch below allows an exceptional real-character slope.
The second branch asks for a local count at scale L (typically comparable
to the square root of s/p) and lower witnesses in several directions.
No peak at the origin, global exponential envelope or comparison between
different contacts is assumed in the oscillation estimate.
-/
noncomputable section
namespace PlanarHarmonic
open Finset Real Filter

def ContactAlternative (η : ℝ) (K B : ℕ) : Prop :=
  ∀ (p : ℝ) (s : ℕ), 0 < s → 0 < p → p ≤ 140 → (B:ℝ) ≤ p*s →
    ∃ L : ℕ, 0 < L ∧ L ≤ s ∧
    ∀ (v : Field), Harmonic v → ∀ (c y : Point), c ∈ square (s/64) →
      InRange s c y → Touch v s p c y →
      η*(s:ℝ)^2 ≤ #(negatives v s) ∨
      (η*(L:ℝ)^2 ≤ #(near v s L y) ∧ Spreads v s p K L c y)

private def loss (K : ℕ) : ℝ := (2*(K:ℝ)+1)^2 * (65536:ℝ)^2

private lemma density_conversion {s K : ℕ} {η : ℝ} (hη : 0 < η)
    {v : Field} (h : (#(square (s/64)):ℝ) * η ≤ (#(negatives v s):ℝ)*(2*(K:ℝ)+1)^2) :
    Many (η/loss K) (512*s) (fun z => v z < 0) := by
  have ht : 2*(512*(s:ℝ))+1 ≤ 65536*(2*((s/64:ℕ):ℝ)+1) := by
    exact_mod_cast (by omega : 2*(512*s)+1 ≤ 65536*(2*(s/64)+1))
  rw [card_square] at h
  push_cast at h
  unfold Many count loss
  change _ ≤ (#(negatives v s):ℝ)
  push_cast
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc
    _ ≤ η * (65536*(2*((s/64:ℕ):ℝ)+1))^2 := by gcongr
    _ ≤ _ := by linarith only [h]

theorem detection_of_contacts {η : ℝ} {K B : ℕ} (hη : 0 < η) (hB : 12 ≤ B)
    (hlocal : ContactAlternative η K B) :
    Detection 140 (η / ((2*(K:ℝ)+1)^2 * 65536^2)) B 512 := by
  intro v hv p m s hp ht hm hb hen hpeak
  have hs : 0 < s := by
    by_contra! h
    have h' : (12:ℝ) ≤ B := by exact_mod_cast hB
    rw [show s=0 by omega,Nat.cast_zero,mul_zero] at hb
    linarith
  apply density_conversion (K:=K) hη
  obtain ⟨L,hL,_,hcontact⟩ := hlocal p s hs hp ht hb
  by_cases hbig : η*(s:ℝ)^2 ≤ #(negatives v s)
  · have hc : (#(square (s/64)):ℝ) ≤ (s:ℝ)^2 := by
      rw [card_square]
      exact_mod_cast (Nat.pow_le_pow_left (by omega : 2*(s/64)+1 ≤ s) 2)
    have hK : 1 ≤ (2*(K:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) K]
    nlinarith only [hbig,mul_le_mul_of_nonneg_right hc hη.le,
      le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) #(negatives v s)) hK]
  have hpick : ∀ c ∈ square (s/64), ∃ y, Touch v s p c y ∧
      Spreads v s p K L c y ∧ η*(L:ℝ)^2 ≤ #(near v s L y) := by
    intro c hc
    obtain ⟨y,hy,hh⟩ := select_contact hp hm hs hen hpeak hc
    obtain ⟨h₁,h₂⟩ := (hcontact v hv c y hc hh hy).resolve_left hbig
    exact ⟨y,hy,h₂,h₁⟩
  choose! Y hY using hpick
  exact area_transfer (Y:=Y) hp hs hL (fun c hc => ⟨(hY c hc).1, (hY c hc).2.1⟩)
    (fun c hc => (hY c hc).2.2)

theorem planar_of_contacts {η : ℝ} {K B : ℕ} (hη : 0 < η) (hB : 12 ≤ B)
    (hlocal : ContactAlternative η K B) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : Field, Harmonic u →
      (¬Constant u → (∀ a b : ℝ, a ≤ b →
        c ≤ limsup (fun n => min (Density n (fun z => u z < a))
          (Density n (fun z => b < u z))) atTop) ∧
        (∃ R : ℕ → ℕ, StrictMono R ∧ ∀ j : ℕ, Both u (-(j:ℝ)) j c (R j))) ∧
      ((∀ᶠ n in atTop, Many (1-c/2) n (fun x => 0 ≤ u x)) → Constant u) :=
  planar_of_detection (detection_of_contacts hη hB hlocal) hB (by decide) (by positivity)

end PlanarHarmonic
