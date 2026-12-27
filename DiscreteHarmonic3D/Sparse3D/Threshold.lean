import Sparse3D.Sharp

namespace Sparse3D
open Finset Filter Sharp
open scoped Classical
noncomputable section

lemma HarmonicIn.mono {u : Field} {s r : ℤ} (h : HarmonicIn r u) (hle : s ≤ r) :
    HarmonicIn s u := by
  intro x y z hp
  exact h x y z (by unfold InBox at *; omega)

/-- The sharp plane count and linear missing-site estimate follow from
the qualitative local inverse theorem alone. -/
theorem sharp_count (localThm : LocalInverse) (A : ℝ) (_hA : 0 < A) :
    ∃ C : ℕ, ∀ᶠ R : ℕ in atTop, ∀ u : Field,
      HarmonicIn (30*R-1) u → ((suppIn u (30*R)).card:ℝ) ≤ A*R^2 →
      ∃ W : Finset Plane, W.card ≤ ⌊A/3480⌋₊ ∧ FamilyCovers W R u ∧
        (holes W u R).card ≤ C*R := by
  let k := ⌊A/3480⌋₊ + 1
  have hk : 0 < (k:ℝ)*3480-A := by
    have he : A/3480 < (k:ℝ) := by
      unfold k
      push_cast
      exact Nat.lt_floor_add_one _
    linarith
  obtain ⟨s,hs⟩ := exists_nat_gt (max 4 ((k:ℝ)*14500/(k*3480-A)))
  have hs' : 4 < s := by
    exact_mod_cast (show (4:ℝ)<s from (le_max_left _ _).trans_lt hs)
  have hgap : (k:ℝ)*14500 < (k*3480-A)*s := by
    rw [mul_comm (k*3480-A)]
    exact (div_lt_iff₀ hk).mp ((le_max_right _ _).trans_lt hs)
  let t := 30*s-30
  have ht : t+30 = 30*s := by unfold t; omega
  let M := ⌈A⌉₊ * (s+1)^2
  obtain ⟨K,L₀,h⟩ := Tiling.enlarged_local localThm M t
  refine ⟨K*(5*K*61),?_⟩
  filter_upwards [eventually_ge_atTop (s*(L₀+s+6*K^2+5*K+1))] with R hR
  intro u hu hsup
  let L := R/s
  have hL : L₀+s+6*K^2+5*K+1 ≤ L := by
    rw [show L=R/s from rfl,Nat.le_div_iff_mul_le (by omega),mul_comm]
    exact hR
  have h₁ : s*L ≤ R := Nat.mul_div_le R s
  have h₂ : R < s*(L+1) := by
    rw [mul_comm,← Nat.div_lt_iff_lt_mul (by omega)]
    exact Nat.lt_succ_self _
  have he : R ≤ (s+1)*L := by nlinarith
  have hl : 4*L ≤ R := (Nat.mul_le_mul_right L hs'.le).trans h₁
  have hr : 1 ≤ R := by omega
  have hbound : (((t+30)*L:ℕ):ℤ) ≤ 30*R := by
    exact_mod_cast (show (t+30)*L ≤ 30*R by rw [ht,Nat.mul_assoc];gcongr)
  have hb : (suppIn u (((t+30)*L:ℕ):ℤ)).card ≤ M*L^2 := by
    apply (card_le_card (supp_mono u hbound)).trans
    have h' : (suppIn u (30*R)).card ≤ ⌈A⌉₊*R^2 := by
      exact_mod_cast hsup.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil A) (sq_nonneg _))
    unfold M
    rw [Nat.mul_assoc,← mul_pow]
    exact h'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _))
  obtain ⟨P,hp,hc⟩ := h L (by omega) u (hu.mono (by omega)) hb
  obtain ⟨T,hT,J,hj,hj',htc,hpriv⟩ := stable_subfamily hc
  have hT' := (card_le_card hT).trans hp
  have he' : t*L + 30*L = 30*(s*L) := by rw [← Nat.add_mul,ht,Nat.mul_assoc]
  have hR' : R ≤ s*L+L := by simpa [Nat.add_mul] using he
  have hsJ : 30*(R:ℤ) ≤ J + 61*L := by
    have hPK : 6*(P.card:ℤ)^2 ≤ (L:ℤ) := by
      exact_mod_cast ((Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hp 2)).trans
        (by omega : 6*K^2 ≤ L))
    omega
  have hJ : (R:ℤ) ≤ J := by omega
  have hu' : HarmonicIn (J+6*T.card) u := hu.mono (by omega)
  let W := T.filter (fun l => ∃ p ∈ suppIn u R, On l p)
  have hW : W ⊆ T := filter_subset _ _
  have hW' : W.card ≤ K := (card_le_card hW).trans hT'
  have hoff : ∀ l ∈ W, |l.2| ≤ 2*(R:ℤ) := by
    intro l h
    obtain ⟨p,hp,hp'⟩ := (mem_filter.mp h).2
    exact offset_small (mem_filter.mp hp).1 hp'
  refine ⟨W,?_,?_,?_⟩
  · by_contra! hbig
    have hkb : k ≤ W.card := hbig
    obtain ⟨V,hV,hV'⟩ := exists_subset_card_eq hkb
    have hb' := count_estimate hu' htc hpriv (hV.trans hW)
      (fun l h => hoff _ (hV h)) hsJ (by omega) (by omega) hr
    rw [hV'] at hb'
    exact max_planes hgap (by omega) hr h₁ hsup hb'
  · intro p h
    obtain ⟨l,hl,ho⟩ := htc.mono (show (R:ℤ) ≤ J + 6*T.card by omega) _ h
    exact ⟨l,mem_filter.mpr ⟨hl,p,h,ho⟩,ho⟩
  · apply (hole_bound hu' htc hpriv hW hJ).trans
    rw [Nat.mul_assoc K, Nat.mul_assoc (5*K)]
    exact Nat.mul_le_mul hW' (Nat.mul_le_mul (by omega) (by omega))

end
end Sparse3D
