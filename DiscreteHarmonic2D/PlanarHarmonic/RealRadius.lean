import PlanarHarmonic.Assembly

/-! The centered squares for nonnegative real radii are exactly the
integer-radius squares at their floors. -/
noncomputable section
namespace PlanarHarmonic
open Filter

theorem square_floor (x : Point) {R : ℝ} (hR : 0 ≤ R) :
    x ∈ square ⌊R⌋₊ ↔ |(x.1 : ℝ)| ≤ R ∧ |(x.2 : ℝ)| ≤ R := by
  rw [mem_square,Nat.le_floor_iff hR,Nat.le_floor_iff hR]
  simp

theorem common_density :
    ∃ c : ℝ, 0 < c ∧ ∀ u : Field, Harmonic u → ¬Constant u →
      (∀ a b : ℝ, a ≤ b →
        c ≤ limsup (fun R : ℝ => min (Density ⌊R⌋₊ (fun z => u z < a))
          (Density ⌊R⌋₊ (fun z => b < u z))) atTop) ∧
      ∃ R : ℕ → ℕ, StrictMono R ∧ ∀ j : ℕ, Both u (-(j:ℝ)) j c (R j) := by
  obtain ⟨c,hc,h⟩ := Packet.planar
  refine ⟨c,hc,?_⟩
  intro u hu hn
  obtain ⟨hl,hR⟩ := (h u hu).1 hn
  refine ⟨?_,hR⟩
  intro a b hab
  let f := fun R : ℝ => min (Density ⌊R⌋₊ (fun z => u z < a)) (Density ⌊R⌋₊ (fun z => b < u z))
  have hn' : ∀ R, 0 ≤ f R := by
    intro R
    unfold f Density
    exact le_min (by positivity) (by positivity)
  have hb : (atTop : Filter ℝ).IsBoundedUnder (· ≤ ·) f :=
    ⟨1,eventually_map.mpr (Eventually.of_forall fun R =>
      (min_le_left _ _).trans (density_le_one ⌊R⌋₊ _))⟩
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht' := ht.limsup_comp_le_limsup (isCoboundedUnder_le_of_le _ hn') hb
  exact (hl a b hab).trans (by simpa [Function.comp_def,f] using ht')

theorem one_sided_liouville :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ u : Field, Harmonic u →
      (∀ᶠ R : ℝ in atTop, Many (1-ε) ⌊R⌋₊ (fun x => 0 ≤ u x)) → Constant u := by
  obtain ⟨c,hc,h⟩ := Packet.planar
  refine ⟨min (c/2) (1/2),lt_min (by positivity) (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num),?_⟩
  intro u hu hs
  apply (h u hu).2
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually hs] with n hn
  simp only [Nat.floor_natCast] at hn
  exact hn.weaken (sub_le_sub_left (min_le_left _ _) _)

end PlanarHarmonic
