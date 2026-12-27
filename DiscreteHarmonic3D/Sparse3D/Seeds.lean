import Sparse3D.Global

/-! Finite counting for random translates. We use an arbitrary injective
schedule in each coordinate, so integer dilation, the odd restriction
and nonzero multiplicities require no separate measure argument. -/
namespace Sparse3D.ShiftCount
open Finset
open scoped Classical
noncomputable section

abbrev Slot := Dir × Bool
abbrev Seed (H : ℕ) := Slot → Fin H

structure Term (H : ℕ) where
  active : Finset Dir
  nonempty : active.Nonempty
  along : Dir → Fin H → ℤ
  up : Dir → Fin H → ℤ
  along_inj : ∀ e ∈ active, Function.Injective (along e)
  up_inj : ∀ e ∈ active, Function.Injective (up e)

variable {H : ℕ}

def step (T : Term H) (a : Seed H) (e : Dir) : Lattice :=
  let s := T.along e (a (e,false))
  e.pull (s,s,T.up e (a (e,true)))

def landing (T : Term H) (p : Lattice) (a : Seed H) : Lattice :=
  p + ∑ e ∈ T.active, step T a e

lemma transverse {e f : Dir} (hne : e ≠ f) {a b z : ℤ}
    (h : e.offset (f.pull (a,a,z)) = e.offset (f.pull (b,b,z))) : a=b := by
  cases e <;> cases f <;> simp [Dir.offset,Dir.push,Dir.pull] at hne h <;> omega

lemma offset_add (e : Dir) (x y : Lattice) :
    e.offset (x+y) = e.offset x + e.offset y := by
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨u,v,w⟩
  cases e <;> simp [Dir.offset,Dir.push] <;> omega

lemma offset_step (T : Term H) (a : Seed H) (e : Dir) :
    e.offset (step T a e) = 0 := by simp [step]

lemma step_eq {T : Term H} {e : Dir} {a b : Seed H} (he : e ∈ T.active)
    (h : step T a e = step T b e) (j : Bool) : a (e,j) = b (e,j) := by
  have hv := e.inj h
  cases j
  · exact T.along_inj e he (congrArg Prod.fst hv)
  · exact T.up_inj e he (congrArg (fun p => p.2.2) hv)

lemma mixed_decode {T : Term H} {p : Lattice} {a b : Seed H} {e f : Dir}
    (he : e ∈ T.active) (hf : f ∈ T.active) (hne : e ≠ f)
    (hl : landing T p a = landing T p b)
    (ho : ∀ i : Slot, i ∉ ({(e,false),(e,true),(f,false)} : Finset Slot) → a i = b i) :
    a = b := by
  have hf' := mem_erase.mpr ⟨hne.symm,hf⟩
  let rest := (T.active.erase e).erase f
  have hr : (∑ d ∈ rest, step T a d) = ∑ d ∈ rest, step T b d := by
    apply sum_congr rfl
    intro d hd
    have h₁ := (mem_erase.mp hd).1
    have h₂ := (mem_erase.mp (mem_erase.mp hd).2).1
    simp only [step,ho (d,false) (by simp [h₁,h₂]),ho (d,true) (by simp [h₂])]
  have hv := add_left_cancel (show p + (∑ d ∈ T.active, step T a d) =
      p + (∑ d ∈ T.active, step T b d) from hl)
  rw [← add_sum_erase _ _ he,← add_sum_erase _ _ he,
      ← add_sum_erase _ _ hf',← add_sum_erase _ _ hf'] at hv
  change step T a e + (step T a f + ∑ d ∈ rest, step T a d) =
    step T b e + (step T b f + ∑ d ∈ rest, step T b d) at hv
  rw [hr,← add_assoc,← add_assoc] at hv
  have hs := add_right_cancel hv
  have h₀ := congrArg e.offset hs
  rw [offset_add,offset_add,offset_step,offset_step,zero_add,zero_add] at h₀
  have hz := ho (f,true) (by simp [hne.symm])
  simp only [step,hz] at h₀
  have ht := T.along_inj f hf (transverse hne h₀)
  have hstep : step T a f = step T b f := by simp [step,ht,hz]
  rw [hstep] at hs
  have heq := step_eq he (add_right_cancel hs)
  funext ⟨d,j⟩
  by_cases h : d=e
  · subst d; exact heq j
  by_cases h' : d=f
  · subst d; cases j <;> assumption
  · exact ho (d,j) (by cases j <;> simp [h,h'])

lemma single_decode {T : Term H} {p : Lattice} {a b : Seed H} {e : Dir}
    (he : T.active = {e}) (hl : landing T p a = landing T p b)
    (ho : ∀ i : Slot, i ∉ ({(e,false),(e,true)} : Finset Slot) → a i = b i) :
    a = b := by
  have h : step T a e = step T b e := by simpa [landing,he] using hl
  funext ⟨d,j⟩
  by_cases hd : d=e
  · subst d
    exact step_eq (by simp [he]) h j
  · exact ho (d,j) (by cases j <;> simp [hd])

theorem seed_bound {Y : Finset Lattice} {E : Finset (Seed H)}
    {f : Seed H → Lattice} (S : Finset Slot)
    (h : ∀ a b, f a = f b → (∀ i ∉ S, a i = b i) → a=b)
    (hy : ∀ a ∈ E, f a ∈ Y) :
    E.card ≤ Y.card * H^(12-S.card) := by
  let enc := fun a : Seed H => (f a, fun i : ↥(Sᶜ) => a i.val)
  have hi : Function.Injective enc := by
    intro a b e
    apply h a b (congrArg Prod.fst e)
    intro i hi
    exact congrFun (congrArg Prod.snd e) ⟨i,mem_compl.mpr hi⟩
  have hs : E.image enc ⊆ Y ×ˢ (univ : Finset (↥(Sᶜ) → Fin H)) := by
    intro q hq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
    exact mem_product.mpr ⟨hy _ ha,mem_univ _⟩
  have hc := card_le_card hs
  have hslot : Fintype.card Slot = 12 := by decide
  rw [card_image_of_injective _ hi,card_product,card_univ,Fintype.card_fun,
    Fintype.card_coe,card_compl,hslot,Fintype.card_fin] at hc
  exact hc

end
end Sparse3D.ShiftCount
