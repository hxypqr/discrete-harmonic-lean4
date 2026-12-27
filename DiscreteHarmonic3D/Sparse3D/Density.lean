import Sparse3D.Planes
import Sparse3D.Minimum

namespace Sparse3D
open Finset Filter
open scoped Topology Classical
noncomputable section

def GlobalCover (P : Finset Plane) (u : Field) : Prop :=
  ∀ p, u p ≠ 0 → ∃ l ∈ P, On l p

def Irredundant (P : Finset Plane) (u : Field) : Prop :=
  ∀ l ∈ P, ¬GlobalCover (P.erase l) u

lemma GlobalCover.restrict {P : Finset Plane} {u : Field} (h : GlobalCover P u) (r : ℤ) :
    FamilyCovers P r u := fun p hp => h p (mem_filter.mp hp).2

theorem GlobalCover.minimal {P : Finset Plane} {u : Field} (h : GlobalCover P u) :
    ∃ W ⊆ P, GlobalCover W u ∧ Irredundant W u := by
  let S := P.powerset.filter (fun W => GlobalCover W u)
  have hs : S.Nonempty := ⟨P,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,h⟩⟩
  obtain ⟨W,hw,hmin⟩ := exists_min_image S Finset.card hs
  obtain ⟨hwp,hwc⟩ := mem_filter.mp hw
  refine ⟨W,mem_powerset.mp hwp,hwc,?_⟩
  intro l hl h'
  have he : W.erase l ∈ S := mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp hwp)),h'⟩
  exact (card_erase_lt_of_mem hl).not_ge (hmin _ he)

theorem in_box_eventually (p : Lattice) :
    ∀ᶠ n : ℕ in atTop, p ∈ box n := by
  rcases p with ⟨x,y,z⟩
  filter_upwards [eventually_ge_atTop (x.natAbs+y.natAbs+z.natAbs)] with n hn
  rw [mem_box]
  unfold InBox
  omega

lemma private_witness {P : Finset Plane} {u : Field} (hc : GlobalCover P u)
    (hi : Irredundant P u) {l : Plane} (hl : l ∈ P) :
    ∃ p, u p ≠ 0 ∧ On l p ∧ ∀ m ∈ P.erase l, ¬ On m p := by
  have hn := hi l hl
  unfold GlobalCover at hn
  push Not at hn
  obtain ⟨p,hp,havoid⟩ := hn
  obtain ⟨m,hm,hon⟩ := hc p hp
  have he : m=l := by
    by_contra he
    exact havoid m (mem_erase.mpr ⟨he,hm⟩) hon
  subst m
  exact ⟨p,hp,hon,havoid⟩

theorem private_eventually {P : Finset Plane} {u : Field} (hc : GlobalCover P u)
    (hi : Irredundant P u) :
    ∀ᶠ n : ℕ in atTop, ∀ l ∈ P, privateAt P u n l := by
  apply (eventually_all_finset P).mpr
  intro l hl
  obtain ⟨p,hp,he,hp'⟩ := private_witness hc hi hl
  filter_upwards [in_box_eventually p] with n hn
  exact ⟨p,mem_filter.mpr ⟨mem_filter.mpr ⟨hn,hp⟩,he,hp'⟩⟩

def cost (P : Finset Plane) : ℕ :=
  (∑ l ∈ P, l.2.natAbs) + P.card*(5*P.card-4)

lemma area_deficit (P : Finset Plane) (n : ℕ) :
    P.card * (2*n+1)^2 ≤ (∑ l ∈ P, (sectionIn l n).card) +
      (∑ l ∈ P, l.2.natAbs)*(2*n+1) := by
  rw [sum_mul,← sum_add_distrib]
  have he : P.card * (2*n+1)^2 = ∑ _l ∈ P, (2*n+1)^2 := by simp
  rw [he]
  apply sum_le_sum
  intro l _
  rw [section_card,show (2*(n:ℤ)+1).toNat = 2*n+1 by omega,pow_two,← Nat.add_mul]
  apply Nat.mul_le_mul_right
  rw [abs_eq_max_neg]
  omega

/-- Explicit two-sided O(n) error at the integer density of an
irredundant finite plane cover. -/
theorem integral_density {P : Finset Plane} {u : Field} (hu : Harmonic u)
    (hc : GlobalCover P u) (hi : Irredundant P u) :
    ∀ᶠ n : ℕ in atTop,
      (suppIn u n).card ≤ P.card * (2*n+1)^2 ∧
      P.card * (2*n+1)^2 ≤ (suppIn u n).card + cost P * (2*n+1) := by
  filter_upwards [private_eventually hc hi] with n hn
  have h := family_lower (hu.in_box ((n:ℤ)+6*P.card)) (hc.restrict _) (Subset.rfl) hn le_rfl
  have h' := family_upper (hc.restrict n)
  have he : (2*(n:ℤ)+1).toNat = 2*n+1 := by omega
  rw [he] at h h'
  refine ⟨h',?_⟩
  have hh := area_deficit P n
  rw [cost,Nat.add_mul,Nat.mul_assoc]
  omega

def density (u : Field) (n : ℕ) : ℝ := ((suppIn u n).card : ℝ) / (2*n+1:ℝ)^2

theorem tendsto_density {P : Finset Plane} {u : Field} (hu : Harmonic u)
    (hc : GlobalCover P u) (hi : Irredundant P u) :
    Tendsto (density u) atTop (𝓝 (P.card:ℝ)) := by
  have hf : Tendsto (fun n : ℕ => (2*n+1:ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) _ tendsto_natCast_atTop_atTop
    intro n
    linarith [(Nat.cast_nonneg (α:=ℝ) n)]
  have hz := (tendsto_const_nhds (x:=(cost P:ℝ))).div_atTop hf
  have ht : Tendsto (fun n : ℕ => (P.card:ℝ)-(cost P:ℝ)/(2*n+1)) atTop (𝓝 (P.card:ℝ)) :=
    by simpa using (tendsto_const_nhds (x:=(P.card:ℝ))).sub hz
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
  · filter_upwards [integral_density hu hc hi] with n hn
    have h : (P.card:ℝ)*(2*n+1:ℝ)^2 ≤ ((suppIn u n).card:ℝ) + cost P*(2*n+1:ℝ) :=
      by exact_mod_cast hn.2
    have hpos : (0:ℝ)<2*n+1 := by positivity
    simp only [density]
    field_simp
    linarith
  · filter_upwards [integral_density hu hc hi] with n hn
    apply (div_le_iff₀ (by positivity : 0 < (2*n+1:ℝ)^2)).mpr
    exact_mod_cast hn.1

end
end Sparse3D
