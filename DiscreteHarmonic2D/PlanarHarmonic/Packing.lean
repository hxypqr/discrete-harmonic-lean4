import PlanarHarmonic.Contact

/-! # Counting negative sites through local incidence
For a fixed center we count its nearby negative sites. For a fixed site
we bound the number of centers that can use it. The resulting finite
double count needs no measurable selection or covering theorem.
-/
noncomputable section
namespace PlanarHarmonic
open Finset Real

def negatives (v : Field) (s : ℕ) := (square (512*s)).filter (fun x => v x < 0)

def near (v : Field) (s L : ℕ) (y : Point) :=
  (negatives v s).filter (fun x => rad (x-y) ≤ L)

private theorem overlap_bound {v : Field} {p : ℝ} {s K L : ℕ} {S : Finset Point}
    {Y : Point → Point} (hp : 0 < p) (hs : 0 < s) (hl : 0 < L)
    (h : ∀ c ∈ S, Touch v s p c (Y c) ∧ Spreads v s p K L c (Y c))
    (x : Point) : #(S.filter (fun c => rad (x-Y c) ≤ L)) ≤ (2*K*L+1)^2 := by
  let F := S.filter (fun c => rad (x-Y c) ≤ L)
  by_cases hf : F.Nonempty
  · obtain ⟨a,ha⟩ := hf
    obtain ⟨ha₀,ha₁⟩ := mem_filter.mp ha
    rw [mul_assoc,←card_square]
    apply card_le_card_of_injOn (fun c => c-a)
    · intro c hc
      obtain ⟨hc₀,hc₁⟩ := mem_filter.mp hc
      have H : rad (Y c-Y a) ≤ 2*L := by
        rw [show Y c-Y a = (x-Y a)-(x-Y c) by abel]
        exact (rad_sub _ _).trans (by omega)
      have hclose := close_centers hp hs hl (h a ha₀).1 (h c hc₀).1 (h a ha₀).2 H
      unfold rad at hclose
      exact (mem_square (c-a) _).mpr (by omega)
    · intro i _ j _
      exact sub_left_inj.mp
  · change #F ≤ _
    simp [not_nonempty_iff_eq_empty.mp hf]

private theorem incidence (S E : Finset Point) (Y : Point → Point) (L : ℕ) :
    ∑ c ∈ S, #(E.filter (fun x => rad (x-Y c) ≤ L)) =
    ∑ x ∈ E, #(S.filter (fun c => rad (x-Y c) ≤ L)) := by
  have aux (A : Finset Point) (q : Point → Prop) [DecidablePred q] :
      #(A.filter q) = ∑ a ∈ A, if q a then 1 else 0 := by
    rw [←sum_filter];simp
  simp_rw [aux]
  rw [sum_comm]

theorem area_transfer {v : Field} {p η : ℝ} {s K L : ℕ} {S : Finset Point}
    {Y : Point → Point} (hp : 0 < p) (hs : 0 < s) (hl : 0 < L)
    (h : ∀ c ∈ S, Touch v s p c (Y c) ∧ Spreads v s p K L c (Y c))
    (hcount : ∀ c ∈ S, η*(L:ℝ)^2 ≤ #(near v s L (Y c))) :
    (#S:ℝ) * η ≤ (#(negatives v s):ℝ) * (2*(K:ℝ)+1)^2 := by
  have hall : (#S:ℝ) * (η*(L:ℝ)^2) ≤ (#(negatives v s):ℝ) * (2*(K:ℝ)*L+1)^2 := by
    calc
      _ = ∑ _c ∈ S, η*(L:ℝ)^2 := by simp
      _ ≤ ∑ c ∈ S, (#(near v s L (Y c)):ℝ) := sum_le_sum hcount
      _ = ∑ x ∈ negatives v s, (#(S.filter (fun c => rad (x-Y c) ≤ L)):ℝ) := by
        unfold near
        exact_mod_cast incidence S (negatives v s) Y L
      _ ≤ ∑ _x ∈ negatives v s, (2*(K:ℝ)*L+1)^2 := by
        apply sum_le_sum
        intro x _
        exact_mod_cast overlap_bound hp hs hl h x
      _ = _ := by simp
  apply le_of_mul_le_mul_right _ (show 0 < (L:ℝ)^2 by positivity)
  rw [mul_assoc,mul_assoc (#(negatives v s):ℝ),←mul_pow]
  refine hall.trans ?_
  have hl' : (1:ℝ) ≤ L := by exact_mod_cast hl
  gcongr
  linarith

end PlanarHarmonic
