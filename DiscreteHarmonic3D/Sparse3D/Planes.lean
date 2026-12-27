import Sparse3D.Directions

/-! The local isolation argument in all six orientations. Counting only
private points avoids any bound for pairwise intersections. -/
namespace Sparse3D
open Finset
noncomputable section
open scoped Classical

def FamilyCovers (P : Finset Plane) (r : ℤ) (u : Field) : Prop :=
  ∀ p ∈ suppIn u r, ∃ l ∈ P, On l p

def privateSites (P : Finset Plane) (u : Field) (J : ℤ) (l : Plane) :=
  (suppIn u J).filter fun p => On l p ∧ ∀ m ∈ P.erase l, ¬ On m p

def privateAt (P : Finset Plane) (u : Field) (J : ℤ) (l : Plane) : Prop :=
  (privateSites P u J l).Nonempty

def otherForms (P : Finset Plane) (l : Plane) : List Form :=
  (P.erase l).toList.map (asForm l.1)

lemma other_eval (P : Finset Plane) (l : Plane) (q : Lattice) :
    (∀ w ∈ otherForms P l, Form.eval w q ≠ 0) ↔
    ∀ m ∈ P.erase l, ¬ On m (l.1.pull q) := by
  constructor
  · intro h m hm he
    exact h (asForm l.1 m) (List.mem_map.mpr ⟨m,mem_toList.mpr hm,rfl⟩)
      ((asForm_zero ..).mpr he)
  · intro h w hw he
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hw
    exact h m (mem_toList.mp hm) ((asForm_zero ..).mp he)

lemma family_adapt {P : Finset Plane} {u : Field} {r : ℤ}
    (hs : FamilyCovers P r u) (l : Plane) :
    covered (otherForms P l) l.2 r (u ∘ l.1.pull) := by
  intro x y z hp he
  obtain ⟨m,hm,hv⟩ := hs (l.1.pull (x,y,z))
    (mem_filter.mpr ⟨(l.1.box_pull _ _).mpr (mem_box.mpr hp),he⟩)
  by_cases h : m = l
  · subst m
    left
    simpa [On] using hv
  · right
    refine ⟨asForm l.1 m, List.mem_map.mpr ⟨m,?_,rfl⟩,(asForm_zero ..).mpr hv⟩
    exact mem_toList.mpr (mem_erase.mpr ⟨h,hm⟩)

theorem private_card {P : Finset Plane} {u : Field} {J : ℤ} {l : Plane} :
    (privateSites P u J l).card =
      (within (isolate (otherForms P l) (u ∘ l.1.pull)) l.2 J).card := by
  have he : privateSites P u J l =
      (within (isolate (otherForms P l) (u ∘ l.1.pull)) l.2 J).image l.1.pull := by
    ext p
    obtain ⟨q,rfl⟩ := Function.RightInverse.surjective (show
        Function.RightInverse l.1.push l.1.pull from l.1.pull_push) p
    have hh (S : Finset Lattice) : l.1.pull q ∈ S.image l.1.pull ↔ q ∈ S := by
      rw [mem_image]
      exact ⟨fun ⟨p,hp,e⟩ => (l.1.inj e) ▸ hp, fun hq => ⟨q,hq,rfl⟩⟩
    rw [hh]
    simp only [privateSites,suppIn,within,planeIn,mem_filter,isolate_ne,other_eval,
      Dir.box_pull,On,Dir.adapted,Function.comp_apply]
    tauto
  rw [he,card_image_of_injective _ l.1.inj]

lemma private_adapt {P : Finset Plane} {u : Field} {J : ℤ} {l : Plane}
    (hp : privateAt P u J l) :
    ∃ j z, InBox J (j+l.2) j z ∧
      isolate (otherForms P l) (u ∘ l.1.pull) (j+l.2,j,z) ≠ 0 := by
  have hc : 0 < (privateSites P u J l).card := card_pos.mpr hp
  rw [private_card] at hc
  obtain ⟨⟨x,j,z⟩,hq⟩ := card_pos.mp hc
  obtain ⟨hm,hn⟩ := mem_filter.mp hq
  obtain ⟨hb,hb'⟩ := mem_plane.mp hm
  have he : x=j+l.2 := by omega
  subst x
  exact ⟨j,z,hb,hn⟩

theorem private_lower {P : Finset Plane} {u : Field} {J r : ℤ} {l : Plane}
    (hu : HarmonicIn r u) (hs : FamilyCovers P r u)
    (hl : l ∈ P) (hp : privateAt P u J l) (hJ : J+6*P.card ≤ r) :
    (sectionIn l J).card ≤ (privateSites P u J l).card +
      (5*P.card-4)*(2*J+1).toNat := by
  have he : (otherForms P l).length + 1 = P.card := by
    simp only [otherForms,List.length_map,length_toList]
    exact card_erase_add_one hl
  have hh := isolate_recursions (J:=J) (l.1.harm hu) (family_adapt hs l) (by omega)
  obtain ⟨j,z,hq,hn⟩ := private_adapt hp
  have hm := rectangle_missing hq hn hh.1 hh.2
  rw [private_card,section_card,← plane_card,← area_split (isolate (otherForms P l) (u ∘ l.1.pull))]
  exact Nat.add_le_add_left (hm.trans (Nat.mul_le_mul_right _ (by omega))) _

lemma private_disjoint {P : Finset Plane} {u : Field} {J : ℤ} :
    Set.PairwiseDisjoint (↑P : Set Plane) (privateSites P u J) := by
  intro m hm l _ hne
  apply disjoint_left.mpr
  intro p hv hw
  exact (mem_filter.mp hw).2.2 m (mem_erase.mpr ⟨hne,hm⟩) (mem_filter.mp hv).2.1

/-- A subfamily can be counted without losing any area to intersections. -/
theorem family_lower {P W : Finset Plane} {u : Field} {J r : ℤ}
    (hu : HarmonicIn r u) (hs : FamilyCovers P r u) (hw : W ⊆ P)
    (hp : ∀ l ∈ W, privateAt P u J l) (hJ : J+6*P.card ≤ r) :
    ∑ l ∈ W, (sectionIn l J).card ≤ (suppIn u J).card +
      W.card*((5*P.card-4)*(2*J+1).toNat) := by
  have hh : W.biUnion (privateSites P u J) ⊆ suppIn u J := by
    intro p h
    obtain ⟨l,_,hl⟩ := mem_biUnion.mp h
    exact (mem_filter.mp hl).1
  have hb := card_le_card hh
  rw [card_biUnion (by
    intro i hi j hj hij
    exact private_disjoint (hw hi) (hw hj) hij)] at hb
  have hc := sum_le_sum (s:=W) (fun l hl => private_lower hu hs (hw hl) (hp l hl) hJ)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hc
  exact hc.trans (Nat.add_le_add_right hb _)

theorem family_upper {P : Finset Plane} {u : Field} {r : ℤ}
    (hs : FamilyCovers P r u) :
    (suppIn u r).card ≤ P.card * (2*r+1).toNat^2 := by
  have inc : suppIn u r ⊆ P.biUnion (fun l => sectionIn l r) := by
    intro p h
    obtain ⟨l,hl,he⟩ := hs _ h
    exact mem_biUnion.mpr ⟨l,hl,mem_filter.mpr ⟨(mem_filter.mp h).1,he⟩⟩
  refine (card_le_card inc).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _l ∈ P, (2*r+1).toNat^2 := by
      apply sum_le_sum
      intro l _
      rw [section_card,pow_two]
      exact Nat.mul_le_mul_right _ (Int.toNat_le_toNat (sub_le_self _ (abs_nonneg _)))
    _ = _ := by simp

end
end Sparse3D
