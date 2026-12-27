import Sparse3D.Global

/-! Finite tiling with uniform constants. Only the local qualitative
cover is used, including when estimating the minimum support up to the
boundary of a large cube. -/
namespace Sparse3D
namespace Tiling
open Finset
open scoped Classical
noncomputable section

def shift (c : Lattice) (u : Field) : Field := fun p => u (c+p)
def move (c : Lattice) (l : Plane) : Plane := (l.1,l.2+l.1.offset c)

lemma move_on {c p : Lattice} {l : Plane} (h : On l p) : On (move c l) (c+p) := by
  rcases c with ⟨a,b,c⟩
  rcases p with ⟨x,y,z⟩
  rcases l with ⟨e,d⟩
  cases e <;> simp [On,move,Dir.offset,Dir.push] at h ⊢ <;> omega

lemma shift_harm {c : Lattice} {u : Field} (hu : Harmonic u) : Harmonic (shift c u) := by
  rintro ⟨x,y,z⟩
  rcases c with ⟨a,b,c⟩
  have he := hu (a+x,b+y,c+z)
  simpa only [HarmonicAt,adjacency,shift,Prod.mk_add_mk,add_assoc,add_sub_assoc] using he

lemma plus_box {p q : Lattice} {r s : ℤ} (hp : p ∈ box r) (hq : q ∈ box s) :
    p+q ∈ box (r+s) := by
  rcases p with ⟨a,b,c⟩
  rcases q with ⟨x,y,z⟩
  simp only [Prod.mk_add_mk,mem_box,InBox] at *
  omega

lemma local_card (u : Field) (c : Lattice) (r s : ℤ) (hc : c ∈ box r) :
    (suppIn (shift c u) s).card ≤ (suppIn u (r+s)).card := by
  rw [← card_image_of_injective _ (show Function.Injective (c+·) from add_right_injective c)]
  apply card_le_card
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  exact mem_filter.mpr ⟨plus_box hc (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩

def dilate (L : ℤ) (q : Lattice) : Lattice := (q.1*L,q.2.1*L,q.2.2*L)

lemma dilate_box {q : Lattice} {t L : ℤ} (h : q ∈ box t) (hl : 0 ≤ L) :
    dilate L q ∈ box (t*L) := by
  rcases q with ⟨x,y,z⟩
  rw [mem_box,InBox] at h
  simp only [dilate,mem_box,InBox,← neg_mul]
  exact ⟨mul_le_mul_of_nonneg_right h.1 hl,mul_le_mul_of_nonneg_right h.2.1 hl,
    mul_le_mul_of_nonneg_right h.2.2.1 hl,mul_le_mul_of_nonneg_right h.2.2.2.1 hl,
    mul_le_mul_of_nonneg_right h.2.2.2.2.1 hl,mul_le_mul_of_nonneg_right h.2.2.2.2.2 hl⟩

lemma grid_step {x t L : ℤ} (hl : 0 < L) (ha : -(t*L) ≤ x) (hb : x ≤ t*L) :
    (-t ≤ x/L ∧ x/L ≤ t) ∧ (-L ≤ x%L ∧ x%L ≤ L) := by
  have hr := Int.emod_nonneg x hl.ne'
  have hr' := Int.emod_lt_of_pos x hl
  have he := Int.emod_add_ediv_mul x L
  refine ⟨⟨?_,?_⟩,by omega,by omega⟩
  · rw [Int.le_ediv_iff_mul_le hl,neg_mul]
    exact ha
  · by_contra! ht
    have hs := mul_le_mul_of_nonneg_right (show t+1 ≤ x/L by omega) hl.le
    rw [add_mul,one_mul] at hs
    omega

lemma grid_split {p : Lattice} {t L : ℤ} (hl : 0 < L) (h : p ∈ box (t*L)) :
    ∃ q ∈ box t, ∃ v ∈ box L, p = dilate L q + v := by
  rcases p with ⟨x,y,z⟩
  rw [mem_box,InBox] at h
  obtain ⟨hx,hx'⟩ := grid_step hl h.1 h.2.1
  obtain ⟨hy,hy'⟩ := grid_step hl h.2.2.1 h.2.2.2.1
  obtain ⟨hz,hz'⟩ := grid_step hl h.2.2.2.2.1 h.2.2.2.2.2
  refine ⟨(x/L,y/L,z/L),mem_box.mpr ?_,(x%L,y%L,z%L),mem_box.mpr ?_,?_⟩
  · unfold InBox; omega
  · unfold InBox; omega
  · simp only [dilate,Prod.mk_add_mk,Prod.mk.injEq]
    have := Int.emod_add_ediv_mul x L
    have := Int.emod_add_ediv_mul y L
    have := Int.emod_add_ediv_mul z L
    omega

lemma shift_local {c : Lattice} {u : Field} {s r : ℤ}
    (hu : HarmonicIn (r+s) u) (hc : c ∈ box r) :
    HarmonicIn s (shift c u) := by
  intro x y z hp
  have hv := plus_box hc (mem_box.mpr hp)
  rcases c with ⟨a,b,c⟩
  rw [Prod.mk_add_mk,Prod.mk_add_mk,mem_box] at hv
  have he := hu _ _ _ hv
  simpa only [HarmonicAt,adjacency,shift,Prod.mk_add_mk,add_assoc,add_sub_assoc] using he

/-- A single scale ratio t suffices to cover a cube of radius tL from
a budget on its (t+30)L enlargement. -/
theorem enlarged_local (localThm : LocalInverse) (A t : ℕ) :
    ∃ K L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ u : Field, HarmonicIn ((((t+30)*L:ℕ):ℤ)-1) u →
      (suppIn u (((t+30)*L:ℕ):ℤ)).card ≤ A*L^2 →
      ∃ P : Finset Plane, P.card ≤ K ∧ FamilyCovers P ((t*L:ℕ):ℤ) u := by
  obtain ⟨K,L₀,h⟩ := localThm A
  refine ⟨(box t).card*K,L₀+1,?_⟩
  intro L hl u hu hb
  have ht (q : Lattice) (hq : q ∈ box t) :
      ∃ P : Finset Plane, P.card ≤ K ∧ FamilyCovers P L (shift (dilate L q) u) := by
    rw [show (((t+30)*L:ℕ):ℤ)-1 = (t:ℤ)*L+(30*L-1) by push_cast;ring] at hu
    apply h L (by omega) _ (shift_local hu (dilate_box hq (by omega)))
    have hs := local_card u (dilate L q) ((t:ℤ)*L) (30*L) (dilate_box hq (by omega))
    rw [show ((t:ℤ)*L+30*L)=(((t+30)*L:ℕ):ℤ) by push_cast;ring] at hs
    exact hs.trans hb
  have ht' (q : Lattice) : ∃ P : Finset Plane, P.card ≤ K ∧
      (q ∈ box t → FamilyCovers P L (shift (dilate L q) u)) := by
    by_cases hq : q ∈ box t
    · obtain ⟨P,hp,hc⟩ := ht q hq
      exact ⟨P,hp,fun _ => hc⟩
    · exact ⟨∅,by simp,fun h => (hq h).elim⟩
  choose P hp hc using ht'
  refine ⟨(box t).biUnion (fun q => (P q).image (move (dilate L q))),?_,?_⟩
  · apply card_biUnion_le.trans
    exact (sum_le_sum (s:=box t) (g:=fun _ => K)
      (fun q _ => card_image_le.trans (hp q))).trans_eq (by simp)
  · intro p hq
    obtain ⟨hm,hn⟩ := mem_filter.mp hq
    rw [Nat.cast_mul] at hm
    obtain ⟨q,hq',v,hv,rfl⟩ := grid_split (by omega) hm
    obtain ⟨m,hm',he⟩ := hc q hq' v (mem_filter.mpr ⟨hv,hn⟩)
    exact ⟨_,mem_biUnion.mpr ⟨q,hq',mem_image_of_mem _ hm'⟩,move_on he⟩

theorem enlarged (localThm : LocalInverse) (A t : ℕ) :
    ∃ K L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ u : Field, Harmonic u →
      (suppIn u (((t+30)*L:ℕ):ℤ)).card ≤ A*L^2 →
      ∃ P : Finset Plane, P.card ≤ K ∧ FamilyCovers P ((t*L:ℕ):ℤ) u := by
  obtain ⟨K,L₀,h⟩ := enlarged_local localThm A t
  exact ⟨K,L₀,fun L hl u hu => h L hl u (hu.in_box _)⟩

end
end Tiling
end Sparse3D
