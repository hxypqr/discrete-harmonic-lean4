import Sparse3D.Density
/-! Proper algebraic support in the affine complex three-space and
quadratic counting by Schwartz-Zippel. -/
namespace Sparse3D
namespace Algebraic
open Finset MvPolynomial
open scoped Classical
noncomputable section

abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℂ

def point (p : Lattice) : Fin 3 → ℂ := ![(p.1:ℂ), (p.2.1:ℂ), (p.2.2:ℂ)]

def Vanishes (u : Field) (f : Poly 3) : Prop :=
  ∀ p, u p ≠ 0 → eval (point p) f = 0

def Proper (u : Field) : Prop := ∃ f : Poly 3, f ≠ 0 ∧ Vanishes u f

def closure (u : Field) : Set (Fin 3 → ℂ) :=
  {x | ∀ f : Poly 3, Vanishes u f → eval x f = 0}

def roots {d : ℕ} (f : Poly d) (S : Finset ℂ) :=
  (Fintype.piFinset fun _ : Fin d => S).filter (fun x => eval x f = 0)

lemma grid_bound {d : ℕ} {f : Poly (d+1)} (hf : f ≠ 0) {S : Finset ℂ}
    (hs : 0 < S.card) : (roots f S).card ≤ f.totalDegree * S.card^d := by
  have h := schwartz_zippel_totalDegree hf S
  have hp : 0 < (S.card : ℚ≥0) := by exact_mod_cast hs
  have h' := (div_le_div_iff₀ (pow_pos hp (d+1)) hp).mp h
  have h'' : (roots f S).card * S.card ≤ f.totalDegree * S.card^(d+1) := by
    unfold roots
    exact_mod_cast h'
  rw [pow_succ,← mul_assoc] at h''
  exact (Nat.le_of_mul_le_mul_right h'' hs)

def values (N : ℕ) := (grids N).image (fun t : ℤ => (t:ℂ))

lemma size_values (N : ℕ) : (values N).card = 2*N+1 := by
  rw [values,card_image_of_injective _ (Int.cast_injective),grid_card]
  omega

lemma point_injective : Function.Injective point := by
  rintro ⟨x,y,z⟩ ⟨a,b,c⟩ h
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  have h₂ := congrFun h 2
  simp [point] at h₀ h₁ h₂
  exact Prod.ext h₀ (Prod.ext h₁ h₂)

lemma point_grid {p : Lattice} {N : ℕ} (hp : p ∈ box N) :
    point p ∈ Fintype.piFinset (fun _ => values N) := by
  rcases p with ⟨x,y,z⟩
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  obtain ⟨h₂,h₃⟩ := mem_product.mp h₂
  rw [Fintype.mem_piFinset]
  intro i
  fin_cases i
  · exact mem_image.mpr ⟨x,h₁,rfl⟩
  · exact mem_image.mpr ⟨y,h₂,rfl⟩
  · exact mem_image.mpr ⟨z,h₃,rfl⟩

theorem polynomial_bound {u : Field} {f : Poly 3} (hf : f ≠ 0) (hv : Vanishes u f)
    (N : ℕ) : (suppIn u N).card ≤ f.totalDegree * (2*N+1)^2 := by
  have h : (suppIn u N).image point ⊆ roots f (values N) := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨hb,hn⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨point_grid hb,hv _ hn⟩
  rw [← size_values N,← card_image_of_injective _ point_injective]
  exact (card_le_card h).trans (grid_bound (d:=2) hf (by rw [size_values]; omega))

def normal {R : Type*} [AddGroup R] (e : Dir) (q : Fin 3 → R) : R :=
  match e with
  | .xy => q 0 - q 1
  | .xy' => q 0 + q 1
  | .xz => q 0 - q 2
  | .xz' => q 0 + q 2
  | .yz => q 1 - q 2
  | .yz' => q 1 + q 2

def eqn (l : Plane) : Poly 3 := normal l.1 X - C (l.2:ℂ)

def carrier (l : Plane) : Set (Fin 3 → ℂ) := {q | normal l.1 q = (l.2:ℂ)}

lemma eval_eqn (l : Plane) (q : Fin 3 → ℂ) :
    eval q (eqn l) = normal l.1 q - (l.2:ℂ) := by
  rcases l with ⟨e,b⟩
  cases e <;> simp [eqn,normal]

lemma eval_integer (l : Plane) (p : Lattice) :
    eval (point p) (eqn l) = ((l.1.offset p - l.2:ℤ):ℂ) := by
  rw [eval_eqn]
  rcases l with ⟨e,b⟩
  rcases p with ⟨x,y,z⟩
  cases e <;> simp [normal,point,Dir.offset,Dir.push]

lemma eqn_ne (l : Plane) : eqn l ≠ 0 := by
  intro h
  have he := eval_integer l (l.1.pull (l.2+1,0,0))
  simp [h] at he

def product (P : Finset Plane) : Poly 3 := ∏ l ∈ P, eqn l

lemma product_ne (P : Finset Plane) : product P ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun l _ => eqn_ne l)

theorem vanishes_product {P : Finset Plane} {u : Field} (h : GlobalCover P u) :
    Vanishes u (product P) := by
  intro p hp
  obtain ⟨l,hl,he⟩ := h p hp
  rw [product,map_prod]
  apply prod_eq_zero hl
  rw [eval_integer,Int.cast_eq_zero,sub_eq_zero]
  exact he

theorem proper_of_cover {P : Finset Plane} {u : Field} (h : GlobalCover P u) : Proper u :=
  ⟨product P,product_ne P,vanishes_product h⟩

theorem closure_subset {P : Finset Plane} {u : Field} (h : GlobalCover P u) :
    closure u ⊆ ⋃ l ∈ P, carrier l := by
  intro x hx
  have h0 := hx _ (vanishes_product h)
  rw [product,map_prod,prod_eq_zero_iff] at h0
  obtain ⟨l,hl,he⟩ := h0
  rw [eval_eqn,sub_eq_zero] at he
  exact Set.mem_biUnion hl he

end
end Algebraic
end Sparse3D
