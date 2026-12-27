import PlanarHarmonic.Shell

/-! # Selecting the four diagonal segments
One can select entire nonnegative adjacent pairs of indices by using
a slightly shorter interval of shell radii. This avoids a deletion algorithm.
-/
noncomputable section
namespace PlanarHarmonic
open Finset

def exceptional (u : Field) (r k : ℕ) : Finset Point :=
  ((square r).filter (fun x => u x < 0)).filter (fun x => rad x = r+k)

theorem common_shell {u : Field} {r : ℕ} (hr : 64 ≤ r)
    (h : (count r (fun x => u x < 0) : ℝ) ≤ (r:ℝ)^2/32) :
    ∃ k : ℕ, 1 ≤ k ∧ r ≤ 16*k ∧ 4*k ≤ r ∧ 5*#(exceptional u r k) ≤ r := by
  let S := Icc (r/16+1) (r/4)
  have hsize : 3*r ≤ 16*#S + 16 := by unfold S;rw [Nat.card_Icc];omega
  have disj : (↑S : Set ℕ).PairwiseDisjoint (exceptional u r) := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h₁ := (mem_filter.mp hx).2
    have h₂ := (mem_filter.mp hy).2
    omega
  have hsum : ∑ k ∈ S, #(exceptional u r k) ≤ count r (fun x => u x < 0) := by
    rw [←card_biUnion disj]
    apply card_le_card
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hi).1
  by_contra! hf
  have hmin : #S*r ≤ 5*count r (fun x => u x < 0) := by
    calc
      _ = ∑ _k ∈ S, r := by simp
      _ ≤ ∑ k ∈ S, 5*#(exceptional u r k) := by
        apply sum_le_sum
        intro k hk
        obtain ⟨h₁,h₂⟩ := mem_Icc.mp hk
        exact (hf k (by omega) (by omega) (by omega)).le
      _ ≤ _ := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ hsum
  have h' : 32*count r (fun x => u x < 0) ≤ r^2 := by
    exact_mod_cast (by linarith : (32:ℝ)*count r (fun x => u x < 0) ≤ (r:ℝ)^2)
  nlinarith [Nat.mul_le_mul_right r hsize,Nat.mul_le_mul_right r hr]

def signed (a : Bool) (j : ℕ) : ℤ := if a then (j:ℤ) else -(j:ℤ)

@[simp] theorem signed_natAbs (a : Bool) (j : ℕ) : (signed a j).natAbs = j := by
  cases a <;> simp [signed]

def node (a b : Bool) (r k j : ℕ) : Point := (signed a j, signed b (r+k-j))

def Nodes (u : Field) (a b : Bool) (r k : ℕ) : Prop :=
  ∃ j : Fin (k+1) → ℕ, StrictMono j ∧ ∀ i, k < j i ∧ j i < r ∧
    j i % 2 = (k+1+(i:ℕ)) % 2 ∧ 0 ≤ u (node a b r k (j i))

theorem alternating_nodes {u : Field} {r k : ℕ} (hr : 64 ≤ r) (hk : 4*k ≤ r)
    (h : 5*#(exceptional u r k) ≤ r) (a b : Bool) : Nodes u a b r k := by
  let g := fun i : ℕ => k+1+2*i
  let v := fun j => u (node a b r k j)
  let P := fun i : ℕ => 0 ≤ v (g i) ∧ 0 ≤ v (g i+1)
  let F := range ((r-k-1)/2)
  let G := F.filter P
  let bad := F.filter (fun i => ¬ P i)
  let φ := fun i => if v (g i) < 0 then g i else g i + 1
  have limits (i : ℕ) : φ i = g i ∨ φ i = g i + 1 := by unfold φ; split <;> simp
  have hbad : #bad ≤ #(exceptional u r k) := by
    apply card_le_card_of_injOn (fun i => node a b r k (φ i))
    · intro i hi
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
      have hneg : v (φ i) < 0 := by
        unfold φ
        split
        · assumption
        · exact lt_of_not_ge fun hnn => h₂ ⟨by linarith,hnn⟩
      have hi' := mem_range.mp h₁
      have hlim := limits i
      unfold g at hlim
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨?_,hneg⟩,?_⟩
      · simp only [mem_square,node,signed_natAbs];omega
      · simp only [rad,node,signed_natAbs];omega
    · intro i _ j _ hij
      have he := congrArg (fun x : Point => x.1.natAbs) hij
      simp only [node,signed_natAbs] at he
      have hi := limits i
      have hj := limits j
      unfold g at hi hj
      omega
  have he : #G + #bad = (r-k-1)/2 :=
    (card_filter_add_card_filter_not (s:=F) P).trans (card_range _)
  have hg : k/2+1 ≤ #G := by omega
  let q : Fin (k+1) → Fin (#G) := fun i => ⟨(i:ℕ)/2, by omega⟩
  let w := G.orderEmbOfFin rfl
  let f : Fin (k+1) → ℕ := fun i => g (w (q i)) + (i:ℕ)%2
  refine ⟨f,?_,?_⟩
  · intro i j hij
    have hij' : (i:ℕ) < j := hij
    by_cases hq : (i:ℕ)/2 = (j:ℕ)/2
    · have hq' : q i = q j := Fin.ext hq
      unfold f
      rw [hq']
      omega
    · have hl : q i < q j := Fin.mk_lt_mk.mpr (by omega)
      have hw := w.strictMono hl
      unfold f g
      omega
  · intro i
    have hw : w (q i) ∈ G := G.orderEmbOfFin_mem rfl _
    obtain ⟨hi,hv⟩ := mem_filter.mp hw
    have ht := mem_range.mp hi
    refine ⟨by unfold f g;omega,by unfold f g;omega,by unfold f g;omega,?_⟩
    change 0 ≤ v (g (w (q i)) + (i:ℕ)%2)
    rcases Nat.mod_two_eq_zero_or_one i.val with h₀|h₁
    · simpa [h₀] using hv.1
    · simpa [h₁] using hv.2

/-- The remaining shell input can be restricted to diagonals carrying
k+1 explicitly ordered nonnegative alternating-parity samples. -/
def DiagonalEstimate (C : ℝ) (r₀ : ℕ) : Prop :=
  ∀ (v : Field), Harmonic v → ∀ r k : ℕ, r₀ ≤ r → 1 ≤ k → r ≤ 16*k → 4*k ≤ r →
    (∀ a b : Bool, Nodes v a b r k) →
    ∀ L : ℝ, 0 ≤ L → (∀ x, rad x ≤ r → |v x| ≤ L) →
      ∀ x, rad x ≤ r+k → |v x| ≤ Real.exp (C*k)*L

theorem shell_of_diagonal {C : ℝ} {r₀ : ℕ} (h : DiagonalEstimate C r₀) :
    ShellBound C (max 64 r₀) := by
  intro u hu r hr hcount
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hr
  obtain ⟨k,hk,hkr,hk',he⟩ := common_shell (u:=u) h₁ (by linarith [sq_nonneg (r:ℝ)])
  exact ⟨k,hk,by omega,h u hu r k h₂ hk hkr hk' (alternating_nodes h₁ hk' he)⟩

end PlanarHarmonic
