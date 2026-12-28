import Sparse3D.FilterLift
import Sparse3D.Minimum

/-! External lattice estimates, in exactly the dimension used in the proof.
The local lower bound and the disjoint-cube packing step are derived here. -/
noncomputable section
open Finset
namespace Sparse3D.External

def point (p : Lattice) : Fin 3 → ℝ := ![p.1,p.2.1,p.2.2]
def asField (f : Lattice → ℝ) : Field := fun p => (f p : ℂ)
def value (P : MvPolynomial (Fin 3) ℝ) (p : Lattice) := MvPolynomial.eval (point p) P

/-- Guadie–Malinnikova, arXiv:1306.1418, Proposition 3 at n = 3.
The buffered specialization uses the equation on the full closed cube. -/
def Extension : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ f : Lattice → ℝ, HarmonicIn N (asField f) →
    ∃ P : MvPolynomial (Fin 3) ℝ, P.totalDegree ≤ 12*N+1 ∧
      Harmonic (asField (value P)) ∧ ∀ p ∈ box N, value P p = f p

/-- Wang, arXiv:2608.01673v2, Theorem 1.1 specialized to d = 3.
The exponent is K₃ − δ₃ = 2. The extremum uses complex-valued fields. -/
def Wang : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
    c*N^2 ≤ (m3 N : ℝ) ∧ m3 N ≤ (2*N+1)^2

lemma project {N : ℕ} {u : Field} (h : HarmonicIn N u) (φ : ℂ →+ ℝ) :
    HarmonicIn N (asField (φ ∘ u)) := by
  intro x y z hp
  have a := congrArg φ (h x y z hp)
  have hm (v : ℂ) : φ (6*v) = 6*φ v := by
    simpa only [nsmul_eq_mul,Nat.cast_ofNat] using map_nsmul φ 6 v
  change φ (adjacency u (x,y,z)) = φ (6*u (x,y,z)) at a
  simp only [adjacency,map_add,hm] at a
  simp only [HarmonicAt,adjacency,asField,Function.comp_apply]
  exact_mod_cast a

/-- A single real projection suffices. No equality of complex and real
minimizers or dimension-independent constant is needed. -/
theorem local_min (G : Extension) {N : ℕ} (hN : 1 ≤ N)
    {u : Field} (h : HarmonicIn N u) (h₀ : u (0,0,0) ≠ 0) :
    m3 N ≤ (suppIn u N).card := by
  obtain ⟨φ,hφ⟩ := Lines.detect h₀
  obtain ⟨P,_,hp,he⟩ := G N hN _ (project h φ)
  have hv : normalized (asField (value P)) := by
    refine ⟨hp,?_⟩
    have ho : (0,0,0) ∈ box N := mem_box.mpr (by unfold InBox;omega)
    simpa [asField,he _ ho] using hφ
  have hmin : m3 N ≤ (suppIn (asField (value P)) N).card :=
    Nat.sInf_le (s:=counts N) ⟨_,hv,rfl⟩
  refine hmin.trans (card_le_card ?_)
  intro p hq
  obtain ⟨hb,hn⟩ := mem_filter.mp hq
  refine mem_filter.mpr ⟨hb,fun hz => hn ?_⟩
  simp [asField,he p hb,hz]

theorem local_lower (G : Extension) (W : Wang) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N → ∀ u : Field, HarmonicIn N u →
      u (0,0,0) ≠ 0 → c*N^2 ≤ ((suppIn u N).card:ℝ) := by
  obtain ⟨c,hc,hw⟩ := W
  refine ⟨c,hc,fun N hN u hu hp => (hw N hN).1.trans ?_⟩
  exact_mod_cast local_min G hN hu hp

def tile (u : Field) (N : ℕ) (p : Lattice) : Finset Lattice :=
  (suppIn (Tiling.shift p u) N).image (p+·)

theorem packing (G : Extension) (W : Wang) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ), 1 ≤ N → ∀ (r : ℤ) (u : Field),
    HarmonicIn (r+N) u → ∀ T : Finset Lattice, T ⊆ suppIn u r →
    (∀ p ∈ T, ∀ q ∈ T, p ≠ q → q-p ∉ box (2*N)) →
    T.card*(c*N^2) ≤ ((suppIn u (r+N)).card:ℝ) := by
  obtain ⟨c,hc,hl⟩ := local_lower G W
  refine ⟨c,hc,?_⟩
  intro N hN r u hu T ht hs
  have bound (p) (hp : p ∈ T) : c*N^2 ≤ ((tile u N p).card:ℝ) := by
    rw [tile,card_image_of_injective _ (show Function.Injective (p+·) from add_right_injective p)]
    obtain ⟨hbox,hne⟩ := mem_filter.mp (ht hp)
    exact hl N hN _ (Tiling.shift_local hu hbox) (by
      simpa only [Tiling.shift,show ((0,0,0):Lattice) = 0 from rfl,add_zero] using hne)
  have hd : (T : Set Lattice).PairwiseDisjoint (tile u N) := by
    intro p hp q hq hne
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨a,ha,ea⟩ := mem_image.mp hz
    obtain ⟨b,hb,eb⟩ := mem_image.mp hz'
    have he : q-p = a-b := by
      change p+a=z at ea
      change q+b=z at eb
      rw [sub_eq_sub_iff_add_eq_add,add_comm a]
      exact eb.trans ea.symm
    apply hs p hp q hq hne
    rw [he]
    have hm := (mem_filter.mp ha).1
    have hm' := (mem_filter.mp hb).1
    rcases a with ⟨x,y,z⟩
    rcases b with ⟨x',y',z'⟩
    simp only [Prod.mk_sub_mk,mem_box,InBox] at hm hm' ⊢
    omega
  have hi : T.biUnion (tile u N) ⊆ suppIn u (r+N) := by
    intro z hz
    obtain ⟨p,hp,hz'⟩ := mem_biUnion.mp hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz'
    obtain ⟨hb,hne⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨Tiling.plus_box (mem_filter.mp (ht hp)).1 hb,hne⟩
  have he := card_le_card hi
  rw [card_biUnion hd] at he
  calc
    _ = ∑ _p ∈ T, c*N^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ p ∈ T, ((tile u N p).card:ℝ) := sum_le_sum bound
    _ ≤ _ := by exact_mod_cast he

end Sparse3D.External
