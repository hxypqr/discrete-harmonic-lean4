import Sparse3D.Stable
import Sparse3D.Tiling

/-! The sharp threshold 3480 comes from the inner-to-outer radii
1 and 30. No private witnesses or density estimates are assumed. -/
namespace Sparse3D
namespace Sharp
open Finset Filter
open scoped Classical
noncomputable section

def holes (W : Finset Plane) (u : Field) (r : ℤ) :=
  (W.biUnion (fun l => sectionIn l r)) \ suppIn u r

lemma private_in_section {P : Finset Plane} {u : Field} {J : ℤ} {l : Plane} :
    privateSites P u J l ⊆ sectionIn l J := by
  intro p h
  have ⟨hs,ho,_⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨(mem_filter.mp hs).1,ho⟩

lemma hole_bound {P W : Finset Plane} {u : Field} {R J : ℤ}
    (hu : HarmonicIn (J+6*P.card) u) (hc : FamilyCovers P (J+6*P.card) u)
    (hp : ∀ l ∈ P, privateAt P u J l) (hw : W ⊆ P) (hJ : R ≤ J) :
    (holes W u R).card ≤ W.card * ((5*P.card-4)*(2*J+1).toNat) := by
  let E (l) := sectionIn l J \ privateSites P u J l
  have hh (l) (hl : l ∈ W) : (E l).card ≤ (5*P.card-4)*(2*J+1).toNat := by
    have := private_lower hu hc (hw hl) (hp l (hw hl)) le_rfl
    unfold E
    rw [card_sdiff_of_subset private_in_section]
    omega
  have hin : holes W u R ⊆ W.biUnion E := by
    rintro ⟨x,y,z⟩ hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    obtain ⟨l,hl,hv⟩ := mem_biUnion.mp hx
    obtain ⟨hb,ho⟩ := mem_filter.mp hv
    refine mem_biUnion.mpr ⟨l,hl,mem_sdiff.mpr ⟨mem_filter.mpr ⟨?_,ho⟩,?_⟩⟩
    · rw [mem_box,InBox] at hb ⊢
      omega
    · intro he
      exact hn (mem_filter.mpr ⟨hb,(mem_filter.mp (mem_filter.mp he).1).2⟩)
  apply (card_le_card hin).trans
  apply card_biUnion_le.trans
  exact (sum_le_sum hh).trans_eq (by simp)

lemma offset_small {l : Plane} {p : Lattice} {R : ℕ} (hb : p ∈ box R) (ho : On l p) :
    |l.2| ≤ 2*(R:ℤ) := by
  rw [← show l.1.offset p=l.2 from ho,Dir.offset,abs_le]
  have hm := (l.1.box_push _ _).mpr hb
  generalize l.1.push p = q at hm ⊢
  rcases q with ⟨x,y,z⟩
  dsimp only
  rw [mem_box,InBox] at hm
  omega

lemma one_area {l : Plane} {R L : ℕ} {J : ℤ}
    (hJ : 30*(R:ℤ) ≤ J+61*L) (h : |l.2| ≤ 2*(R:ℤ)) :
    3480*R^2 ≤ (sectionIn l J).card + 14396*(R*L) := by
  rw [section_card]
  let a := (2*J+1-|l.2|).toNat
  let b := (2*J+1).toNat
  have ha : (58:ℤ)*R-122*L ≤ a := by unfold a; omega
  have hb : (60:ℤ)*R-122*L ≤ b := by unfold b; omega
  change 3480*R^2 ≤ a*b + _
  by_cases he : (58:ℤ)*R-122*L ≤ 0
  · have hm := mul_nonpos_of_nonpos_of_nonneg he (Int.natCast_nonneg R)
    zify
    nlinarith [Int.natCast_nonneg (a*b),Int.natCast_nonneg (R*L)]
  · have hm := mul_le_mul ha hb (by omega) (Int.natCast_nonneg a)
    zify
    nlinarith [sq_nonneg (L:ℤ)]

lemma count_estimate {P W : Finset Plane} {u : Field} {J : ℤ} {R L : ℕ}
    (hu : HarmonicIn (J+6*P.card) u) (hc : FamilyCovers P (J+6*P.card) u)
    (hp : ∀ l ∈ P, privateAt P u J l) (hw : W ⊆ P)
    (hoff : ∀ l ∈ W, |l.2| ≤ 2*(R:ℤ))
    (hJ : 30*(R:ℤ) ≤ J+61*L) (hJ' : J ≤ 30*(R:ℤ))
    (hK : 5*P.card ≤ L) (hr : 1 ≤ R) :
    W.card*(3480*R^2) ≤ (suppIn u (30*R)).card + W.card*(14500*(R*L)) := by
  have ha := sum_le_sum (s:=W) (fun l hl => one_area hJ (hoff l hl))
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_const,smul_eq_mul] at ha
  have hs := family_lower hu hc hw (fun l hl => hp _ (hw hl)) le_rfl
  have hh := card_le_card (supp_mono u hJ')
  have he : (5*P.card-4)*(2*J+1).toNat ≤ 61*(R*L) := by
    calc
      _ ≤ L*(61*R) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have hb := hs.trans (Nat.add_le_add hh (Nat.mul_le_mul_left W.card he))
  apply ha.trans
  apply (Nat.add_le_add_right hb _).trans
  rw [Nat.add_assoc,← Nat.mul_add]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

theorem max_planes {k s R L n : ℕ} {A : ℝ}
    (hs : (k:ℝ)*14500 < (k*3480-A)*s) (hs' : 0 < s) (hr : 1 ≤ R)
    (hL : s*L ≤ R) (hn : (n:ℝ) ≤ A*R^2)
    (hc : k*(3480*R^2) ≤ n + k*(14500*(R*L))) : False := by
  have hpos : (0:ℝ)<s := by exact_mod_cast hs'
  have hr' : (0:ℝ)<R := by exact_mod_cast (show 0<R by omega)
  have hm : (k:ℝ)*(3480*R^2) ≤ A*R^2 + k*(14500*(R*L:ℝ)) :=
    (show (k:ℝ)*(3480*R^2) ≤ n + k*(14500*(R*L:ℝ)) by exact_mod_cast hc).trans
      (add_le_add_left hn _)
  have ht : (s:ℝ)*L ≤ R := by exact_mod_cast hL
  have h₁ := mul_lt_mul_of_pos_right hs (sq_pos_of_pos hr')
  have h₂ := mul_le_mul_of_nonneg_right hm hpos.le
  have h₃ := mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ k*14500*R)
  linarith

end
end Sharp
end Sparse3D
