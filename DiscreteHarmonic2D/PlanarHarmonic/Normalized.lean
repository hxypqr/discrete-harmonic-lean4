import PlanarHarmonic.Tilt

/-! # Reduction to oscillation of one normalized solution
All coordinates in the sole remaining estimate are relative to zero.
-/
noncomputable section
namespace PlanarHarmonic
open Real Finset Filter

def Tilted (q g : Field) : Prop := ∀ z,
    exp (q e₁) * g (z+e₁) + exp (-q e₁) * g (z-e₁) +
      exp (q e₂) * g (z+e₂) + exp (-q e₂) * g (z-e₂) = 4 * g z

def localNeg (g : Field) (s : ℕ) := (diamond s).filter (fun x => g x < 0)

def Oscillation (η : ℝ) (K B : ℕ) : Prop :=
  ∀ (p : ℝ) (s : ℕ), 0 < s → 0 < p → p ≤ 140 → (B:ℝ) ≤ p*s →
    ∃ L : ℕ, 0 < L ∧ L ≤ s ∧
      ∀ q g : Field, (∀ x y, q (x+y) = q x + q y) →
        p/256 ≤ |q e₁|+|q e₂| → |q e₁|+|q e₂| ≤ 8*p →
        Tilted q g → |g 0| = 1 →
        (∀ z ∈ square s, |g z| ≤ exp (p/(32*s)*radiusSq z)) →
        η*(s:ℝ)^2 ≤ #(localNeg g s) ∨
        (η*(L:ℝ)^2 ≤ #(localNeg g L) ∧
          ∀ a b : Bool, ∃ z ∈ square s, beyond L a z.1 ∧ beyond L b z.2 ∧
            radiusSq z ≤ K*(L:ℝ)^2 ∧ exp (-(p/(32*s)*(K*(L:ℝ)^2))) ≤ |g z|)

private theorem slope_size {s : ℕ} {p : ℝ} {c y : Point}
    (hs : 0 < s) (hp : 0 < p) (hr : InRange s c y) :
    p/256 ≤ |slope p s c y e₁|+|slope p s c y e₂| ∧
    |slope p s c y e₁|+|slope p s c y e₂| ≤ 8*p := by
  have A : |slope p s c y e₁|+|slope p s c y e₂| = 2*(p/(32*s))*rad (y-c) := by
    have hab (k : ℤ) : (k.natAbs:ℝ) = |(k:ℝ)| := by
      rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    simp only [slope,dot,e₁,e₂,Int.cast_one,Int.cast_zero,mul_one,mul_zero,add_zero,zero_add,
      abs_mul,abs_of_pos (show 0 < 2*(p/(32*s)) by positivity),rad,Nat.cast_add,hab]
    rw [mul_add]
  rw [A]
  have low : (s:ℝ) ≤ 16*(rad (y-c):ℝ) := by exact_mod_cast hr.1
  have high : (rad (y-c):ℝ) ≤ 128*(s:ℝ) := by exact_mod_cast hr.2
  constructor <;> field_simp <;> linarith

theorem contacts_of_oscillation {η : ℝ} {K B : ℕ} (ho : Oscillation η K B) :
    ContactAlternative η (2*K) B := by
  intro p s hs hp ht hb
  obtain ⟨L,hL,hLs,H⟩ := ho p s hs hp ht hb
  refine ⟨L,hL,hLs,?_⟩
  intro v hv c y hc hr hy
  have interior (z : Point) (hz : z ∈ square s) : y+z ∈ square (512*s) := by
    have h₀ := hr.2
    rw [mem_square] at hc hz ⊢
    simp only [rad,Prod.fst_sub,Prod.snd_sub] at h₀
    simp only [Prod.fst_add,Prod.snd_add]
    omega
  let g := profile v p s c y
  let q := slope p s c y
  have sign (x : Point) (hx : g x < 0) : v (y+x) < 0 := by
    by_contra! h
    apply not_le_of_gt hx
    unfold g profile
    positivity
  have htq (x z : Point) : q (x+z) = q x+q z := by
    unfold q slope dot
    simp only [Prod.fst_add,Prod.snd_add,Int.cast_add]
    ring
  have ht' := slope_size hs hp hr
  have hq := H q g htq ht'.1 ht'.2 (profile_equation hv s p c y)
    (profile_bounds hy).1 (fun z hz => (profile_bounds hy).2 z (interior z hz))
  have move {n : ℕ} (hn : n ≤ s) (x : Point) (hx : x ∈ localNeg g n) :
      y+x ∈ negatives v s ∧ rad (y+x-y) ≤ n := by
    obtain ⟨hx₁,hx₂⟩ := mem_filter.mp hx
    have hx₃ := (mem_diamond _ _).mp hx₁
    exact ⟨mem_filter.mpr ⟨interior _ (square_mono hn (mem_filter.mp hx₁).1), sign x hx₂⟩,
      by simpa using hx₃⟩
  rcases hq with h|⟨h,hw⟩
  · left
    refine h.trans (Nat.cast_le.mpr ?_)
    exact card_le_card_of_injOn (fun x => y+x) (fun x hx => (move le_rfl x hx).1)
      (fun _ _ _ _ => add_left_cancel)
  · right
    constructor
    · refine h.trans (Nat.cast_le.mpr ?_)
      exact card_le_card_of_injOn (fun x => y+x) (fun x hx => mem_filter.mpr (move hLs x hx))
        (fun _ _ _ _ => add_left_cancel)
    · apply spreads_of_profile hp hs hy
      intro a b
      obtain ⟨z,hz,h₁,h₂,h₃,h₄⟩ := hw a b
      exact ⟨z,interior z hz,h₁,h₂,h₃,h₄⟩

theorem planar_of_oscillation {η : ℝ} {K B : ℕ} (hη : 0 < η) (hB : 12 ≤ B)
    (ho : Oscillation η K B) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : Field, Harmonic u →
      (¬Constant u → (∀ a b : ℝ, a ≤ b →
        c ≤ limsup (fun n => min (Density n (fun z => u z < a))
          (Density n (fun z => b < u z))) atTop) ∧
        (∃ R : ℕ → ℕ, StrictMono R ∧ ∀ j : ℕ, Both u (-(j:ℝ)) j c (R j))) ∧
      ((∀ᶠ n in atTop, Many (1-c/2) n (fun x => 0 ≤ u x)) → Constant u) :=
  planar_of_contacts hη hB (contacts_of_oscillation ho)
end PlanarHarmonic
