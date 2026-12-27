import Sparse3D.Missing

/-! The six characteristic directions as concrete signed permutations.
`pull` maps the adapted chart to the original coordinates. -/
namespace Sparse3D
noncomputable section

inductive Dir | xy | xy' | xz | xz' | yz | yz'
deriving Fintype, DecidableEq

abbrev Plane := Dir × ℤ
namespace Dir

def pull : Dir → Lattice → Lattice
  | xy, (x,y,z) => (x,y,z)
  | xy', (x,y,z) => (x,-y,z)
  | xz, (x,y,z) => (x,z,y)
  | xz', (x,y,z) => (x,z,-y)
  | yz, (x,y,z) => (z,x,y)
  | yz', (x,y,z) => (z,x,-y)

def push : Dir → Lattice → Lattice
  | xy, (x,y,z) => (x,y,z)
  | xy', (x,y,z) => (x,-y,z)
  | xz, (x,y,z) => (x,z,y)
  | xz', (x,y,z) => (x,-z,y)
  | yz, (x,y,z) => (y,z,x)
  | yz', (x,y,z) => (y,-z,x)

@[simp] theorem push_pull (e : Dir) (q : Lattice) : e.push (e.pull q) = q := by
  rcases q with ⟨x,y,z⟩
  cases e <;> simp [push,pull]
@[simp] theorem pull_push (e : Dir) (q : Lattice) : e.pull (e.push q) = q := by
  rcases q with ⟨x,y,z⟩
  cases e <;> simp [push,pull]
theorem inj (e : Dir) : Function.Injective e.pull :=
  Function.LeftInverse.injective (fun x => e.push_pull x)

@[simp] theorem box_pull (e : Dir) (r : ℤ) (q : Lattice) :
    e.pull q ∈ box r ↔ q ∈ box r := by
  rcases q with ⟨x,y,z⟩
  cases e <;> simp only [pull,mem_box,InBox] <;> omega

@[simp] theorem box_push (e : Dir) (r : ℤ) (q : Lattice) :
    e.push q ∈ box r ↔ q ∈ box r := by rw [← box_pull e r (e.push q),pull_push]

lemma harm (e : Dir) {u : Field} {r : ℤ} (h : HarmonicIn r u) :
    HarmonicIn r (u ∘ e.pull) := by
  intro x y z hp
  have hc (p : Lattice) (hp' : p ∈ box r) : HarmonicAt u p := by
    rcases p with ⟨a,b,c⟩
    exact h _ _ _ (mem_box.mp hp')
  have hv := hc _ ((box_pull e r (x,y,z)).mpr (mem_box.mpr hp))
  cases e <;> simp only [HarmonicAt,adjacency,Function.comp_apply,pull,
    neg_add_rev,sub_eq_add_neg,neg_neg,add_comm (1:ℤ),add_comm (-1:ℤ)] at hv ⊢ <;> linear_combination hv

def offset (e : Dir) (p : Lattice) : ℤ := (e.push p).1-(e.push p).2.1

@[simp] theorem adapted (e : Dir) (p : Lattice) :
    e.offset (e.pull p) = p.1-p.2.1 := by simp [offset]

end Dir

def On (l : Plane) (p : Lattice) : Prop := l.1.offset p = l.2
instance (l : Plane) (p : Lattice) : Decidable (On l p) :=
  inferInstanceAs (Decidable (l.1.offset p = l.2))

def sectionIn (l : Plane) (r : ℤ) : Finset Lattice :=
  (box r).filter (On l)

lemma section_pull (l : Plane) (r : ℤ) :
    sectionIn l r = (planeIn l.2 r).image l.1.pull := by
  ext p
  simp only [sectionIn,planeIn,On,Dir.offset,Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨hm,he⟩
    exact ⟨l.1.push p,⟨(l.1.box_push r p).mpr hm,he⟩,l.1.pull_push p⟩
  · rintro ⟨q,⟨hm,he⟩,rfl⟩
    exact ⟨(l.1.box_pull r q).mpr hm,by simpa using he⟩

lemma section_card (l : Plane) (r : ℤ) :
    (sectionIn l r).card = (2*r+1-|l.2|).toNat * (2*r+1).toNat := by
  rw [section_pull,Finset.card_image_of_injective _ l.1.inj,plane_card]

def asForm (e : Dir) (l : Plane) : Form :=
  ⟨(l.1.offset (e.pull (1,0,0)):ℂ),(l.1.offset (e.pull (0,1,0)):ℂ),
   (l.1.offset (e.pull (0,0,1)):ℂ),-(l.2:ℂ)⟩

set_option maxHeartbeats 1200000 in
theorem asForm_eval (e : Dir) (l : Plane) (p : Lattice) :
    (asForm e l).eval p = ((l.1.offset (e.pull p)-l.2:ℤ):ℂ) := by
  rcases p with ⟨x,y,z⟩
  rcases l with ⟨d,t⟩
  cases d <;> cases e <;> simp [asForm,Form.eval,Dir.offset,Dir.push,Dir.pull] <;> ring

@[simp] theorem asForm_zero (e : Dir) (l : Plane) (p : Lattice) :
    (asForm e l).eval p = 0 ↔ On l (e.pull p) := by
  rw [asForm_eval,Int.cast_eq_zero,sub_eq_zero]
  rfl

end
end Sparse3D
