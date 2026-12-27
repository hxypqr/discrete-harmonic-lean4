import PlanarHarmonic.Segments
import PlanarHarmonic.Rows

/-! # Paired samples strictly to the left of the midpoint -/
noncomputable section
namespace PlanarHarmonic
open Finset Real

theorem thin_shell {u : Field} {r : ℕ} (hr : 128 ≤ r)
    (h : (count r (fun x => u x < 0) : ℝ) ≤ (r:ℝ)^2/256) :
    ∃ k : ℕ, 1 ≤ k ∧ r ≤ 32*k ∧ 8*k ≤ r ∧ 16*#(exceptional u r k) ≤ r := by
  let S := Icc (r/32+1) (r/8)
  have hsize : 3*r ≤ 32*#S + 32 := by unfold S;rw [Nat.card_Icc];omega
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
  have hmin : #S*r ≤ 16*count r (fun x => u x < 0) := by
    calc
      _ = ∑ _k ∈ S, r := by simp
      _ ≤ ∑ k ∈ S, 16*#(exceptional u r k) := by
        apply sum_le_sum
        intro k hk
        obtain ⟨h₁,h₂⟩ := mem_Icc.mp hk
        exact (hf k (by omega) (by omega) (by omega)).le
      _ ≤ _ := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ hsum
  have h' : 256*count r (fun x => u x < 0) ≤ r^2 := by
    exact_mod_cast (by linarith : (256:ℝ)*count r (fun x => u x < 0) ≤ (r:ℝ)^2)
  nlinarith [Nat.mul_le_mul_right r hsize,Nat.mul_le_mul_right r hr]

def cell (t i : ℕ) : Point := (i,(t:ℤ)-i)

theorem left_samples {u : Field} {r k : ℕ} (hr : 128 ≤ r) (hk : 8*k ≤ r)
    (h : 16*#(exceptional u r k) ≤ r) (e : ℕ) :
    ∃ j : ℕ → ℕ, (∀ i l, i < l → l < k → j i < j l) ∧
      (∀ i, i < k → k ≤ j i ∧ 2*j i < r+k) ∧
      ∀ i, i < k → 0 ≤ (-1:ℝ)^(k+i) * ((-1:ℝ)^e * row u (r+k) (j i)) := by
  let g := fun i : ℕ => 2*((k+1)/2+i)
  let v := fun j => u (cell (r+k) j)
  let P := fun i : ℕ => 0 ≤ v (g i) ∧ 0 ≤ v (g i+1)
  let F := range (r/5)
  let G := F.filter P
  let bad := F.filter (fun i => ¬ P i)
  let φ := fun i => if v (g i) < 0 then g i else g i + 1
  have limits (i : ℕ) : φ i = g i ∨ φ i = g i + 1 := by unfold φ; split <;> simp
  have hbad : #bad ≤ #(exceptional u r k) := by
    apply card_le_card_of_injOn (fun i => cell (r+k) (φ i))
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
      · simp only [mem_square,cell];omega
      · simp only [rad,cell];omega
    · intro i _ j _ hij
      have he := congrArg (fun x : Point => x.1.natAbs) hij
      simp only [cell,Int.natAbs_natCast] at he
      have hi := limits i
      have hj := limits j
      unfold g at hi hj
      omega
  have he : #G + #bad = r/5 :=
    (card_filter_add_card_filter_not (s:=F) P).trans (card_range _)
  have hg : k ≤ #G := by omega
  let w := fun i : ℕ => if hi : i < #G then G.orderEmbOfFin rfl ⟨i,hi⟩ else 0
  have hw (i : ℕ) (hi : i<k) : w i ∈ G := by
    unfold w
    rw [dif_pos (hi.trans_le hg)]
    exact G.orderEmbOfFin_mem rfl _
  let f := fun i => g (w i) + (k+i+e)%2
  refine ⟨f,?_,?_,?_⟩
  · intro i l il hl
    have hm : w i < w l := by
      unfold w
      rw [dif_pos (il.trans_le (hl.trans_le hg).le),dif_pos (hl.trans_le hg)]
      exact (G.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr il)
    unfold f g
    omega
  · intro i hi
    have ht := mem_range.mp (mem_filter.mp (hw i hi)).1
    unfold f g
    omega
  · intro i hi
    have hv : P (w i) := (mem_filter.mp (hw i hi)).2
    have hf : 0 ≤ v (f i) := by
      unfold f
      rcases Nat.mod_two_eq_zero_or_one (k+i+e) with h₀|h₁
      · simpa [h₀] using hv.1
      · simpa [h₁] using hv.2
    rw [row,←mul_assoc,←mul_assoc,←pow_add,←pow_add,
      show k+i+e+f i=2*((k+i+e+f i)/2) by unfold f g;omega,pow_mul]
    norm_num
    exact hf

theorem right_half {u : Field} (hu : Harmonic u) {r k : ℕ}
    (hr : 128 ≤ r) (hk : 8*k ≤ r) (h : 16*#(exceptional u r k) ≤ r)
    {L : ℝ} (hl : 0 ≤ L) (hin : ∀ x, rad x ≤ r → |u x| ≤ L)
    {i : ℕ} (hi : r+k ≤ 2*i) (hy : i+2*k ≤ r+k) :
    |row u (r+k) i| ≤ (6^k*L)*exp (r+k:ℝ) := by
  have aux (e : ℕ) : (-1:ℝ)^e * row u (r+k) i ≤ (6^k*L)*exp (r+k:ℝ) := by
    obtain ⟨j,hj,h₁,h₂⟩ := left_samples hr hk h e
    let f : ℕ → ℝ := ((-1:ℝ)^e) • row u (r+k)
    have hd (z : ℕ) (hz : k ≤ z) (hz' : z+k ≤ i) : diff k f z ≤ 6^k * L := by
      refine le_trans (le_abs_self _) ?_
      unfold diff f
      rw [fwdDiff_iter_const_smul,Pi.smul_apply,smul_eq_mul,abs_mul]
      simpa using propagated_diff hu hin k (t:=r+k) le_rfl hz (by omega)
    refine (alternating_endpoint (by positivity) f (by omega : k ≤ i) (by omega) hd
      j hj (fun z hz => ⟨(h₁ z hz).1,by have := (h₁ z hz).2;omega⟩) h₂).trans ?_
    gcongr
    exact_mod_cast (by omega : i ≤ r+k)
  have h₀ := aux 0
  have h₁ := aux 1
  norm_num at h₀ h₁
  exact abs_le.mpr ⟨by linarith,h₀⟩

end PlanarHarmonic
