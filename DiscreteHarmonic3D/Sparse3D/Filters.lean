import Sparse3D.Extract
import Sparse3D.Tiling

namespace Sparse3D.ShiftCount
open Finset
open scoped Classical
noncomputable section

abbrev Choice (M : ℕ) := Fin M × Fin (2*M)
abbrev Assignment (M : ℕ) := Dir → Choice M

variable {M H : ℕ}

def along (i : Choice M) (j : Fin H) : ℤ := (i.1.val+1 : ℤ) * (2*j.val+1)
def high (i : Choice M) (j : Fin H) : ℤ := (i.2.val+1 : ℤ) * (j.val+1)

def displacement (a : Seed H) (e : Dir) (i : Choice M) : Lattice :=
  let s := along i (a (e,false))
  e.pull (s,s,high i (a (e,true)))

/-- One factor of the form 1−S_e. Every nonconstant summand uses both
a positive multiple of the odd diagonal shift and a positive multiple
of the vertical shift. Its weight can be arbitrary. -/
def factor (a : Seed H) (w : Dir → Choice M → ℂ) (e : Dir) (u : Field) : Field :=
  fun p => u p + ∑ i : Choice M, w e i * u (p + displacement a e i)

def chain (a : Seed H) (w : Dir → Choice M → ℂ) (L : List Dir) (u : Field) : Field :=
  L.foldr (factor a w) u

theorem chain_support (_hM : 0 < M) (a : Seed H) (w : Dir → Choice M → ℂ)
    (L : List Dir) (hd : L.Nodup) (u : Field) (p : Lattice) (h : chain a w L u p ≠ u p) :
    ∃ E : Finset Dir, E.Nonempty ∧ E ⊆ L.toFinset ∧ ∃ j : Assignment M,
      u (p + ∑ e ∈ E, displacement a e (j e)) ≠ 0 := by
  induction L generalizing p with
  | nil => exact (h rfl).elim
  | cons e L ih =>
    obtain ⟨hn,hd'⟩ := List.nodup_cons.mp hd
    by_cases hrest : chain a w L u p = u p
    · have hex : ∃ i : Choice M, chain a w L u (p + displacement a e i) ≠ 0 := by
        by_contra! hh
        apply h
        change chain a w L u p +
          (∑ i : Choice M, w e i * chain a w L u (p + displacement a e i)) = u p
        simp [hh,hrest]
      obtain ⟨i,hi⟩ := hex
      let q := p + displacement a e i
      by_cases hq : chain a w L u q = u q
      · refine ⟨{e},singleton_nonempty _,by simp,fun _ => i,?_⟩
        rw [sum_singleton]
        exact hq ▸ hi
      obtain ⟨E,hE,hsub,j,hj⟩ := ih hd' q hq
      have he : e ∉ E := fun he => hn (List.mem_toFinset.mp (hsub he))
      refine ⟨insert e E,insert_nonempty ..,?_,Function.update j e i,?_⟩
      · rw [List.toFinset_cons]
        exact insert_subset_insert e hsub
      · rw [sum_insert he,Function.update_self,← add_assoc]
        have eq : (∑ f ∈ E,displacement a f (Function.update j e i f)) =
            ∑ f ∈ E,displacement a f (j f) := by
          apply sum_congr rfl
          intro f hf
          rw [Function.update_of_ne (show f ≠ e from fun h => he (h ▸ hf))]
        rwa [eq]
    · obtain ⟨E,hE,hsub,j,hj⟩ := ih hd' p hrest
      exact ⟨E,hE,hsub.trans (by simp),j,hj⟩

def pattern (H : ℕ) (E : {s : Finset Dir // s.Nonempty}) (j : Assignment M) :
    Term H where
  active := E.val
  nonempty := E.property
  along := fun e => along (j e)
  up := fun e => high (j e)
  along_inj := by
    intro e _ x y h
    unfold along at h
    have hh := mul_left_cancel₀ (by positivity : ((j e).1.val:ℤ)+1≠0) h
    exact Fin.ext (by omega)
  up_inj := by
    intro e _ x y h
    unfold high at h
    have hh := mul_left_cancel₀ (by positivity : ((j e).2.val:ℤ)+1≠0) h
    exact Fin.ext (by omega)

def terms (M H : ℕ) : Finset (Term H) :=
  (univ : Finset ({s : Finset Dir // s.Nonempty} × Assignment M)).image
    (fun q => pattern H q.1 q.2)

def budget (M : ℕ) : ℕ :=
  Fintype.card ({s : Finset Dir // s.Nonempty} × Assignment M)

theorem terms_card (M H : ℕ) : (terms M H).card ≤ budget M :=
  card_image_le.trans_eq card_univ

lemma step_box (a : Seed H) (e : Dir) (i : Choice M) :
    displacement a e i ∈ box (2*M*H) := by
  have ha (j : Fin H) : 0 ≤ along i j ∧ along i j ≤ 2*(M:ℤ)*H := by
    unfold along
    refine ⟨by positivity,?_⟩
    calc
      _ ≤ (M:ℤ)*(2*H) := mul_le_mul (by omega) (by omega) (by positivity) (by positivity)
      _ = _ := by ring
  have hb (j : Fin H) : 0 ≤ high i j ∧ high i j ≤ 2*(M:ℤ)*H := by
    unfold high
    exact ⟨by positivity, mul_le_mul (by omega) (by omega) (by positivity) (by positivity)⟩
  simp only [displacement,Dir.box_pull,mem_box,InBox]
  have h₁ := ha (a (e,false))
  have h₂ := hb (a (e,true))
  omega

lemma sum_box (a : Seed H) (E : Finset Dir) (j : Assignment M) :
    (∑ e ∈ E, displacement a e (j e)) ∈ box (E.card*(2*(M:ℤ)*H)) := by
  induction E using Finset.induction_on with
  | empty => simp [box,grids];rfl
  | @insert e E hn ih =>
    rw [sum_insert hn,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm ((E.card:ℤ)*_)]
    exact Tiling.plus_box (step_box a e (j e)) ih

theorem forces_from_chain {R : ℕ} {u : Field} {p : Lattice} (hM : 0 < M)
    (hR : 12*M*H ≤ R) (hp : p ∈ suppIn u R)
    (hc : ∀ a : Seed H, ∃ w : Dir → Choice M → ℂ,
      chain a w (univ : Finset Dir).toList u p = 0) :
    Forces p (suppIn u (2*R)) (budget M) H := by
  refine ⟨terms M H,terms_card M H,?_⟩
  intro a
  obtain ⟨w,hw⟩ := hc a
  obtain ⟨E,hE,_,j,hj⟩ := chain_support hM a w _ (nodup_toList _) u p
    (hw.trans_ne (Ne.symm (mem_filter.mp hp).2))
  have hs : E.card ≤ 6 := (card_le_univ E).trans_eq (by decide)
  have hr : (R:ℤ) + E.card*(2*(M:ℤ)*H) ≤ 2*R := by
    have he : (E.card:ℤ) ≤ 6 := by omega
    have hx : 12*(M:ℤ)*H ≤ R := by exact_mod_cast hR
    linarith [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 2*(M:ℤ)*H)]
  have hq := Tiling.plus_box (mem_filter.mp hp).1 (sum_box a E j)
  refine ⟨pattern H ⟨E,hE⟩ j,mem_image.mpr ⟨(⟨E,hE⟩,j),mem_univ _,rfl⟩,?_⟩
  exact supp_mono u hr (mem_filter.mpr ⟨hq,hj⟩)

end
end Sparse3D.ShiftCount
