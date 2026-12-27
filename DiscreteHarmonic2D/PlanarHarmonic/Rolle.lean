import PlanarHarmonic.Basic
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.LinearAlgebra.Lagrange

/-! # An alternating-sign inequality for discrete interpolation
Use the discrete intermediate value principle with a monic nodal polynomial
as a comparison function. No conditioning estimate for a Vandermonde
matrix is needed.
-/
noncomputable section
namespace PlanarHarmonic
open Finset Polynomial Real

abbrev diff (k : ℕ) (f : ℕ → ℝ) := (fwdDiff 1)^[k] f

private theorem up_step (f : ℕ → ℝ) {i j : ℕ} {c : ℝ}
    (hlt : i<j) (hi : c * f i ≤ 0) (hj : 0 ≤ c * f j) :
    ∃ t, i ≤ t ∧ t < j ∧ 0 ≤ c * (fwdDiff 1 f t) := by
  by_contra! h
  have hall : ∀ n : ℕ, i ≤ n → n ≤ j → c * f n ≤ 0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact fun _ => hi
    | succ n hn ih =>
      intro hnj
      have ht := h n hn (by omega)
      unfold fwdDiff at ht
      linarith [ih (by omega)]
  have hlast := h (j-1) (by omega) (by omega)
  unfold fwdDiff at hlast
  rw [Nat.sub_add_cancel (by omega)] at hlast
  linarith [hall (j-1) (by omega) (by omega)]

/-- A discrete Rolle inequality with weak signs and strict location. -/
theorem alternating_rolle {a b k : ℕ} (f : ℕ → ℝ) (j : Fin (k+1) → ℕ)
    (hmono : StrictMono j)
    (hj : ∀ i, a ≤ j i ∧ j i ≤ b)
    (hs : ∀ i : Fin (k+1), 0 ≤ (-1:ℝ)^(k+(i:ℕ)) * f (j i)) :
    ∃ x : ℕ, a ≤ x ∧ x+k ≤ b ∧ 0 ≤ diff k f x := by
  induction k generalizing b f with
  | zero =>
    refine ⟨j 0,(hj 0).1,(hj 0).2,?_⟩
    simpa [diff] using hs 0
  | succ k ih =>
    have hloc (i : Fin (k+1)) :
        ∃ t, j i.castSucc ≤ t ∧ t < j i.succ ∧
          0 ≤ (-1:ℝ)^(k+(i:ℕ)) * fwdDiff 1 f t := by
      apply up_step _ (hmono Fin.castSucc_lt_succ)
      · have h := hs i.castSucc
        rw [Fin.val_castSucc, show k+1+(i:ℕ)=k+(i:ℕ)+1 by omega, pow_succ] at h
        linarith
      · have h := hs i.succ
        rw [Fin.val_succ,show k+1+((i:ℕ)+1)=k+(i:ℕ)+2 by omega,pow_add] at h
        norm_num at h
        exact h
    choose w hw using hloc
    have hw' : StrictMono w := by
      intro i l hil
      have h : i.succ ≤ l.castSucc := Fin.mk_le_mk.mpr hil
      exact ((hw i).2.1.trans_le (hmono.monotone h)).trans_le (hw l).1
    have hw'' : ∀ i, a ≤ w i ∧ w i ≤ b-1 := by
      intro i
      have h := (hw i).2.1.trans_le (hj i.succ).2
      exact ⟨(hj i.castSucc).1.trans (hw i).1,by omega⟩
    have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) ((hw 0).2.1.trans_le (hj _).2)
    obtain ⟨x,hx,hy,hz⟩ := ih (fwdDiff 1 f) w hw' hw'' (fun i => (hw i).2.2)
    exact ⟨x,hx,by omega,by simpa only [diff,Function.iterate_succ_apply] using hz⟩

theorem diff_poly (P : ℝ[X]) (k : ℕ) (hP : P.Monic) (hk : P.natDegree=k) (x : ℕ) :
    diff k (fun t => P.eval t) x = (k.factorial:ℝ) := by
  have he (i : ℕ) (z : ℕ) :
      diff i (fun t => P.eval t) z = (fwdDiff (1:ℝ))^[i] P.eval z := by
    induction i generalizing z with
    | zero => rfl
    | succ i hi =>
      unfold diff
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      simp only [fwdDiff] at *
      exact congrArg₂ (· - ·) (by simpa [diff,fwdDiff] using hi (z+1)) (hi z)
  rw [he,←hk,P.fwdDiff_iter_degree_eq_factorial,hP.leadingCoeff]
  simp

/-- An endpoint with k prescribed alternating weak signs to its left
is bounded by the kth forward difference times the exponential scale. -/
theorem alternating_endpoint {a k x : ℕ} {M : ℝ} (hm : 0 ≤ M)
    (f : ℕ → ℝ) (ha : a ≤ x) (hx : 0 < x)
    (hd : ∀ z, a ≤ z → z+k ≤ x → diff k f z ≤ M)
    (j : ℕ → ℕ) (hj : ∀ i l, i < l → l < k → j i < j l)
    (hl : ∀ i, i < k → a ≤ j i ∧ j i < x)
    (hs : ∀ i, i < k → 0 ≤ (-1:ℝ)^(k+i) * f (j i)) :
    f x ≤ M * exp (x:ℝ) := by
  by_contra! hbig
  let P := Lagrange.nodal (range k) (fun i => (j i:ℝ))
  let g : ℕ → ℝ := fun i => P.eval i
  have hk : P.natDegree = k := by simp [P,Lagrange.natDegree_nodal]
  have ht (z : ℕ) : diff k g z = (k.factorial:ℝ) :=
    diff_poly P k Lagrange.nodal_monic hk z
  have hj₀ (i : ℕ) (hi : i<k) : g (j i)=0 := by
    exact Lagrange.eval_nodal_at_node (s:=range k) (v:=fun i => (j i:ℝ)) (mem_range.mpr hi)
  have hbound : g x ≤ (x:ℝ)^k := by
    unfold g P
    rw [Lagrange.eval_nodal]
    have hp : ∏ i ∈ range k, ((x:ℝ)-(j i:ℝ)) ≤ ∏ _i ∈ range k, (x:ℝ) :=
      Finset.prod_le_prod (fun i hi => by
        exact sub_nonneg.mpr (Nat.cast_le.mpr (hl i (mem_range.mp hi)).2.le))
        (fun i _ => sub_le_self _ (by positivity))
    simpa using hp
  let c := f x/(x:ℝ)^k
  have hfx : 0 < f x := lt_of_le_of_lt (by positivity) hbig
  have hc : 0 < c := by unfold c; positivity
  have hck : M < c * (k.factorial:ℝ) := by
    have he := (mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp (x:ℝ)
      (show 0 ≤ (x:ℝ) by positivity) k) hm).trans_lt hbig
    unfold c
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)] at he
    rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
    exact he
  let F : ℕ → ℝ := f + (-c) • g
  let J : Fin (k+1) → ℕ := fun i => if (i:ℕ)<k then j i else x
  have hstrict : StrictMono J := by
    intro i l hil
    have hil' : (i:ℕ)<l := hil
    have hi : (i:ℕ)<k := by omega
    unfold J
    rw [if_pos hi]
    split
    · exact hj i l hil' (by assumption)
    · exact (hl i hi).2
  have hJ : ∀ i, a ≤ J i ∧ J i ≤ x := by
    intro i
    unfold J
    split
    · rename_i hi; exact ⟨(hl i hi).1,(hl i hi).2.le⟩
    · exact ⟨ha,le_rfl⟩
  have hsign : ∀ i : Fin (k+1), 0 ≤ (-1:ℝ)^(k+(i:ℕ)) * F (J i) := by
    intro i
    unfold J F
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    split
    · rename_i hi
      rw [hj₀ i hi,mul_zero,add_zero]
      exact hs i hi
    · rename_i hi
      have he : (i:ℕ)=k := by omega
      rw [he,←two_mul,pow_mul]
      norm_num
      have he' : c * (x:ℝ)^k = f x := div_mul_cancel₀ _ (by positivity)
      linarith [mul_le_mul_of_nonneg_left hbound hc.le]
  obtain ⟨z,hz,hz',hge⟩ := alternating_rolle F J hstrict hJ hsign
  unfold F diff at hge
  rw [fwdDiff_iter_add,fwdDiff_iter_const_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hge
  change 0 ≤ diff k f z + -c*diff k g z at hge
  rw [ht z] at hge
  linarith [hd z hz hz']

end PlanarHarmonic
