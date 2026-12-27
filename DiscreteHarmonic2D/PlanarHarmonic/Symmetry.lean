import PlanarHarmonic.Interior

/-! # Reflections and interchanging the coordinates -/
noncomputable section
namespace PlanarHarmonic
open Real Finset

structure Ready (u : Field) (r k : ℕ) (L : ℝ) : Prop where
  harmonic : Harmonic u
  shell : 16*#(exceptional u r k) ≤ r
  inner : ∀ x, rad x ≤ r → |u x| ≤ L

variable {u : Field} {r k : ℕ} {L : ℝ}

def mirror (x : Point) : Point := (-x.1,x.2)

theorem Ready.transport (hu : Ready u r k L) (f : Point → Point)
    (hf : Function.Injective f) (h₁ : Harmonic (u ∘ f))
    (h₂ : ∀ z, rad (f z) = rad z) (h₃ : ∀ z ∈ square r, f z ∈ square r) :
    Ready (u ∘ f) r k L := by
  refine ⟨h₁,Nat.le_trans (Nat.mul_le_mul_left _ ?_) hu.shell,?_⟩
  · apply card_le_card_of_injOn f _ hf.injOn
    intro x hx
    obtain ⟨hs,he⟩ := mem_filter.mp hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h₃ x ha,hb⟩,(h₂ x).trans he⟩
  · intro x hx
    exact hu.inner _ ((h₂ x).trans_le hx)

theorem Ready.flip (hu : Ready u r k L) : Ready (u ∘ mirror) r k L := by
  apply hu.transport
  · intro x y h
    simpa [mirror] using congrArg mirror h
  · rintro ⟨x,y⟩
    have h := hu.harmonic (-x,y)
    simp only [Function.comp_apply,mirror,e₁,e₂,Prod.mk_add_mk,Prod.mk_sub_mk,sub_zero,add_zero,
      neg_add,neg_sub] at *
    rw [show (1:ℤ)-x = -x+1 by ring, ←sub_eq_add_neg]
    linarith
  · simp [rad,mirror]
  · simp [mirror]

theorem Ready.swap (hu : Ready u r k L) : Ready (u ∘ Prod.swap) r k L := by
  apply hu.transport
  · exact Prod.swap_injective
  · rintro ⟨x,y⟩
    have h := hu.harmonic (y,x)
    simp [e₁,e₂] at *
    linarith
  · simp [rad, add_comm]
  · simp [and_comm]

theorem oriented {P : Field → ℤ → ℤ → Prop}
    (base : ∀ v, Ready v r k L → ∀ i j : ℤ, 0 ≤ j → j ≤ i → P v i j)
    (flip₁ : ∀ (v : Field) (i j : ℤ), P (v ∘ mirror) (-i) j → P v i j)
    (swap : ∀ (v : Field) (i j : ℤ), P (v ∘ Prod.swap) j i → P v i j)
    (hu : Ready u r k L) (i j : ℤ) : P u i j := by
  have pos (v : Field) (hv : Ready v r k L) (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      P v a b := by
    rcases le_total b a with he|he
    · exact base v hv a b hb he
    · exact swap v a b (base _ hv.swap b a ha he)
  have half (v : Field) (hv : Ready v r k L) (a b : ℤ) (hb : 0 ≤ b) : P v a b := by
    rcases le_total 0 a with he|he
    · exact pos v hv a b he hb
    · exact flip₁ _ _ _ (pos _ hv.flip (-a) b (by omega) hb)
  rcases le_total 0 j with hj|hj
  · exact half u hu i j hj
  · exact swap _ _ _ (flip₁ _ _ _ (swap _ _ _ (half _ hu.swap.flip.swap i (-j) (by omega))))

theorem axis_symmetry {u : Field} {r k m : ℕ} {L A : ℝ}
    (h : ∀ v, Ready v r k L → ∀ i j : ℕ, j ≤ i → i+j ≤ r+k → i ≤ m → |v (i,j)| ≤ A)
    (hu : Ready u r k L) (x : Point) (hd : rad x ≤ r+k) (hs : x ∈ square m) :
    |u x| ≤ A := by
  let P := fun (v : Field) (i j : ℤ) =>
    i.natAbs + j.natAbs ≤ r+k → i.natAbs ≤ m → j.natAbs ≤ m → |v (i,j)| ≤ A
  have H : P u x.1 x.2 := by
    apply oriented (P:=P) _ _ _ hu
    · intro v hv i j hj hi hz hx _
      simpa only [Int.natCast_natAbs,abs_of_nonneg hj,abs_of_nonneg (hj.trans hi)]
        using h v hv i.natAbs j.natAbs (by omega) hz hx
    · intro v i j h' hl hx hy
      simpa only [Function.comp_apply,mirror,neg_neg] using h' (by omega) (by omega) hy
    · intro v i j h' hl hx hy
      exact h' (by omega) hy hx
  rw [mem_square] at hs
  exact H hd hs.1 hs.2

end PlanarHarmonic
