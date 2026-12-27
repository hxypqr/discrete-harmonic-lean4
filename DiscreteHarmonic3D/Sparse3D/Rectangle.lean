import Sparse3D.Lines

namespace Sparse3D
noncomputable section
open Finset
open scoped Classical

def grids (r : ℤ) := Icc (-r) r
def box (r : ℤ) := (grids r) ×ˢ ((grids r) ×ˢ (grids r))
def suppIn (u : Field) (r : ℤ) := (box r).filter (fun x => u x ≠ 0)
def planeIn (d r : ℤ) := (box r).filter (fun x => x.1-x.2.1 = d)
def within (u : Field) (d r : ℤ) := (planeIn d r).filter (fun x => u x ≠ 0)
def missing (u : Field) (d r : ℤ) := (planeIn d r).filter (fun x => u x = 0)
def jLo (d r : ℤ) := max (-r) (-r-d)
def jHi (d r : ℤ) := min r (r-d)
def spanJ (d r : ℤ) := Icc (jLo d r) (jHi d r)

@[simp] lemma mem_box {x y z r : ℤ} : (x,y,z) ∈ box r ↔ InBox r x y z := by
  simp [InBox,box,grids,and_assoc]

@[simp] lemma mem_plane {x y z r d : ℤ} : (x,y,z) ∈ planeIn d r ↔
    InBox r x y z ∧ x-y=d := by simp [planeIn]

@[simp] lemma mem_spanJ {j r d : ℤ} : j ∈ spanJ d r ↔
    -r ≤ j+d ∧ j+d ≤ r ∧ -r ≤ j ∧ j ≤ r := by
  simp only [spanJ,mem_Icc,jLo,jHi,max_le_iff,le_min_iff]
  omega

lemma grid_card (r : ℤ) : (grids r).card = (2*r+1).toNat := by
  rw [grids,Int.card_Icc]
  omega

lemma spanJ_card (d r : ℤ) : (spanJ d r).card = (2*r+1-|d|).toNat := by
  rw [spanJ,Int.card_Icc,jLo,jHi,abs_eq_max_neg]
  omega

def place (d : ℤ) (q : ℤ × ℤ) : Lattice := (q.1+d,q.1,q.2)

lemma plane_card (d r : ℤ) :
    (planeIn d r).card = (2*r+1-|d|).toNat * (2*r+1).toNat := by
  have h : planeIn d r = ((spanJ d r) ×ˢ (grids r)).image (place d) := by
    ext ⟨x,y,z⟩
    rw [mem_plane,mem_image]
    constructor
    · rintro ⟨h,hxy⟩
      refine ⟨(y,z),mem_product.mpr ⟨mem_spanJ.mpr ?_,mem_Icc.mpr ?_⟩,?_⟩
      · unfold InBox at h; omega
      · unfold InBox at h; omega
      · have : y+d=x := by omega
        simp [place,this]
    · rintro ⟨⟨j,k⟩,hp,he⟩
      obtain ⟨hj,hk⟩ := mem_product.mp hp
      rw [mem_spanJ] at hj
      rw [grids,mem_Icc] at hk
      simp only [place,Prod.mk.injEq] at he
      unfold InBox
      omega
  rw [h,card_image_of_injective,card_product,spanJ_card,grid_card]
  exact fun a b eq => congrArg Prod.snd eq

lemma area_split (u : Field) (d r : ℤ) :
    (within u d r).card + (missing u d r).card = (planeIn d r).card := by
  rw [Nat.add_comm]
  exact card_filter_add_card_filter_not (s:=planeIn d r) (fun p => u p = 0)

/-- A nonzero point propagates to the full finite rectangle, except
at most rH−1 points per row and 2*rV−1 exceptional rows. -/
theorem rectangle_missing {u : Field} {d r j₀ z₀ : ℤ} {rH rV : ℕ}
    (hp : InBox r (j₀+d) j₀ z₀) (hne : u (j₀+d,j₀,z₀) ≠ 0)
    (hF : VanishIn r (F^[rH] u)) (hB : VanishIn r (B^[rV] u)) :
    (missing u d r).card ≤ ((rH-1)+(2*rV-1)) * (2*r+1).toNat := by
  let J := spanJ d r
  let Z := grids r
  let A := Z.filter (fun z => u (j₀+d,j₀,z)=0)
  let E := fun z => J.filter (fun j => u (j+d,j,z)=0)
  unfold InBox at hp
  have ha : A.card < 2*rV := by
    apply Lines.column_zeros (a:= -r) (b:=r) (by omega) (by omega) hne
    · intro z hz ht
      exact hB _ _ _ (by unfold InBox; omega)
    · intro z hz
      obtain ⟨h,h'⟩ := mem_filter.mp hz
      exact ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2,h'⟩
  have hb (z) (hz : z ∈ Z \ A) : (E z).card < rH := by
    obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
    have h₁ := mem_Icc.mp hz
    have h₂ : u (j₀+d,j₀,z) ≠ 0 := fun he => hz' (mem_filter.mpr ⟨hz,he⟩)
    apply Lines.row_zeros (a:=jLo d r) (b:=jHi d r)
      (by unfold jLo; omega) (by unfold jHi; omega) h₂
    · intro j hj hj'
      unfold jLo at hj
      unfold jHi at hj'
      exact hF _ _ _ (by unfold InBox; omega)
    · intro j hj
      obtain ⟨h,h'⟩ := mem_filter.mp hj
      exact ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2,h'⟩
  let Q := (Z \ A).biUnion (fun z => (E z).image (fun j => (j+d,j,z)))
  have hQ : Q.card ≤ (rH-1) * (2*r+1).toNat := by
    calc
      Q.card ≤ ∑ z ∈ Z \ A, ((E z).image (fun j => (j+d,j,z))).card :=
        card_biUnion_le
      _ ≤ ∑ _z ∈ Z \ A, (rH-1) := by
        apply sum_le_sum
        intro z hz
        have := hb z hz
        exact card_image_le.trans (by omega)
      _ = (rH-1)*(Z \ A).card := by simp [mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ ((card_le_card sdiff_subset).trans_eq (grid_card r))
  have he : (J ×ˢ A).card ≤ (2*rV-1)*(2*r+1).toNat := by
    rw [card_product,mul_comm]
    apply Nat.mul_le_mul (by omega)
    rw [show J=spanJ d r from rfl,spanJ_card]
    exact Int.toNat_le_toNat (sub_le_self _ (abs_nonneg d))
  have hs : missing u d r ⊆ Q ∪ (J ×ˢ A).image (place d) := by
    rintro ⟨x,y,z⟩ h
    obtain ⟨hm,hn⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_plane.mp hm
    have hz : z ∈ Z := mem_Icc.mpr (by unfold InBox at hx; omega)
    have hj : y ∈ J := mem_spanJ.mpr (by unfold InBox at hx; omega)
    have hxy : x = y+d := by omega
    subst x
    by_cases h : z ∈ A
    · exact mem_union_right _ (mem_image.mpr ⟨(y,z),mem_product.mpr ⟨hj,h⟩,rfl⟩)
    · exact mem_union_left _ (mem_biUnion.mpr ⟨z,mem_sdiff.mpr ⟨hz,h⟩,
        mem_image.mpr ⟨y,mem_filter.mpr ⟨hj,hn⟩,rfl⟩⟩)
  rw [Nat.add_mul]
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add hQ (card_image_le.trans he)))

theorem stack_missing {u : Field} {S : Finset ℤ} {d r j₀ z₀ : ℤ}
    (hp : InBox (r-3*S.card) (j₀+d) j₀ z₀) (hne : u (j₀+d,j₀,z₀) ≠ 0)
    (hh : HarmonicIn r u) (hs : StackIn r u S) :
    (missing u d (r-3*S.card)).card ≤ (3*S.card-2) * (2*(r-3*S.card)+1).toNat := by
  have h := slab_lift hh hs
  have h' : VanishIn (r-3*S.card) (F^[S.card] u) := by
    intro x y z hxyz
    exact h.1 _ _ _ (by unfold InBox at *; omega)
  apply (rectangle_missing hp hne h' h.2).trans
  exact Nat.mul_le_mul_right _ (by omega)

end
end Sparse3D
