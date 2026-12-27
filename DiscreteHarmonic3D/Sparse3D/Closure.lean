import Sparse3D.Algebraic

namespace Sparse3D.Algebraic
open Finset Filter MvPolynomial
open scoped Classical
noncomputable section

def chart {R : Type*} [AddGroup R] (e : Dir) (b : R)
    (t : Fin 2 → R) : Fin 3 → R :=
  match e with
  | .xy => ![t 0+b,t 0,t 1]
  | .xy' => ![t 0+b,-t 0,t 1]
  | .xz => ![t 0+b,t 1,t 0]
  | .xz' => ![t 0+b,t 1,-t 0]
  | .yz => ![t 1,t 0+b,t 0]
  | .yz' => ![t 1,t 0+b,-t 0]

def restrictTo (l : Plane) : Poly 3 →ₐ[ℂ] Poly 2 :=
  bind₁ (chart l.1 (C (l.2:ℂ)) X)

lemma eval_restrict (l : Plane) (p : Poly 3) (t : Fin 2 → ℂ) :
    eval t (restrictTo l p) = eval (chart l.1 (l.2:ℂ) t) p := by
  change aeval t (bind₁ (chart l.1 (C (l.2:ℂ)) X) p) = _
  rw [aeval_bind₁,aeval_eq_eval]
  congr 2
  funext i
  rcases l with ⟨e,b⟩
  cases e <;> fin_cases i <;> simp [chart]

lemma chart_onto (l : Plane) {x : Fin 3 → ℂ} (h : x ∈ carrier l) :
    ∃ t : Fin 2 → ℂ, chart l.1 (l.2:ℂ) t = x := by
  rcases l with ⟨e,b⟩
  cases e <;> simp only [carrier,Set.mem_setOf_eq,normal] at h
  · use ![x 1,x 2]
    funext i; fin_cases i <;> simp [chart]
    linear_combination -h
  · use ![-x 1,x 2]
    funext i; fin_cases i <;> simp [chart]
    linear_combination -h
  · use ![x 2,x 1]
    funext i; fin_cases i <;> simp [chart]
    linear_combination -h
  · use ![-x 2,x 1]
    funext i; fin_cases i <;> simp [chart]
    linear_combination -h
  · use ![x 2,x 0]
    funext i; fin_cases i <;> simp [chart]
    linear_combination -h
  · use ![-x 2,x 0]
    funext i; fin_cases i <;> simp [chart]
    linear_combination -h

lemma chart_integer (l : Plane) (j z : ℤ) :
    chart l.1 (l.2:ℂ) ![(j:ℂ),(z:ℂ)] =
      point (l.1.pull (j+l.2,j,z)) := by
  rcases l with ⟨e,b⟩
  cases e <;> simp [chart,Dir.pull,point]

def param (l : Plane) (p : Lattice) : Fin 2 → ℂ :=
  ![((l.1.push p).2.1:ℂ),((l.1.push p).2.2:ℂ)]

lemma param_right (l : Plane) {p : Lattice} (h : On l p) :
    chart l.1 (l.2:ℂ) (param l p) = point p := by
  obtain ⟨⟨x,j,z⟩,rfl⟩ := Function.RightInverse.surjective (show
      Function.RightInverse l.1.push l.1.pull from l.1.pull_push) p
  simp only [On,Dir.adapted] at h
  have he : x=j+l.2 := by omega
  subst x
  simp only [param,Dir.push_pull]
  exact chart_integer l j z

lemma param_grid {l : Plane} {p : Lattice} {N : ℕ} (hp : p ∈ box N) :
    param l p ∈ Fintype.piFinset (fun _ => values N) := by
  have hm := (l.1.box_push _ _).mpr hp
  obtain ⟨h₂,h₃⟩ := mem_product.mp (mem_product.mp hm).2
  rw [Fintype.mem_piFinset]
  intro i
  fin_cases i
  · exact mem_image.mpr ⟨_,h₂,rfl⟩
  · exact mem_image.mpr ⟨_,h₃,rfl⟩

theorem private_upper {l : Plane} {u : Field} {p : Poly 3}
    (hv : Vanishes u p) (h : restrictTo l p ≠ 0) (P : Finset Plane) (N : ℕ) :
    (privateSites P u N l).card ≤ (restrictTo l p).totalDegree * (2*N+1) := by
  have hinj : Set.InjOn (param l) (privateSites P u N l) := by
    intro a ha b hb he
    apply point_injective
    rw [← param_right l (mem_filter.mp ha).2.1,← param_right l (mem_filter.mp hb).2.1,he]
  have inc : (privateSites P u N l).image (param l) ⊆ roots (restrictTo l p) (values N) := by
    intro q hq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
    have ⟨hb,hne⟩ := mem_filter.mp (mem_filter.mp ha).1
    refine mem_filter.mpr ⟨param_grid hb,?_⟩
    rw [eval_restrict,param_right l (mem_filter.mp ha).2.1,hv _ hne]
  rw [← card_image_iff.mpr hinj]
  have hg := grid_bound (d:=1) h (S:=values N) (by rw [size_values]; omega)
  rw [size_values,pow_one] at hg
  exact (card_le_card inc).trans hg

theorem dense_on_each_plane {P : Finset Plane} {u : Field} (hu : Harmonic u)
    (hc : GlobalCover P u) (hi : Irredundant P u) {p : Poly 3}
    (hv : Vanishes u p) {l : Plane} (hl : l ∈ P) : restrictTo l p = 0 := by
  by_contra h
  obtain ⟨N,hn,hp⟩ := ((eventually_ge_atTop
    ((restrictTo l p).totalDegree + l.2.natAbs + 5*P.card)).and
      (private_eventually hc hi)).exists
  have hm := private_lower (hu.in_box ((N:ℤ)+6*P.card)) (hc.restrict _) hl (hp l hl) le_rfl
  rw [section_card,show (2*(N:ℤ)+1).toNat=2*N+1 by omega] at hm
  have hupp := private_upper hv h P N
  have hb := hm.trans (Nat.add_le_add_right hupp _)
  rw [← Nat.add_mul] at hb
  have hs := Nat.le_of_mul_le_mul_right hb (by omega)
  rw [abs_eq_max_neg] at hs
  omega

/-- The complex Zariski closure is exactly the union of the affine
complexifications of the planes of an irredundant global cover. -/
theorem closure_eq {P : Finset Plane} {u : Field} (hu : Harmonic u)
    (hc : GlobalCover P u) (hi : Irredundant P u) :
    closure u = ⋃ l ∈ P, carrier l := by
  apply Set.Subset.antisymm (closure_subset hc)
  intro q hq p hv
  obtain ⟨l,hl,h⟩ := Set.mem_iUnion₂.mp hq
  obtain ⟨t,rfl⟩ := chart_onto l h
  rw [← eval_restrict,dense_on_each_plane hu hc hi hv hl,map_zero]

set_option maxHeartbeats 1500000 in
lemma eqn_rigid {l m : Plane} (h : restrictTo l (eqn m) = 0) : l = m := by
  have he (j z : ℤ) : m.1.offset (l.1.pull (j+l.2,j,z)) = m.2 := by
    have ha := eval_restrict l (eqn m) ![(j:ℂ),(z:ℂ)]
    rw [chart_integer,eval_integer,h,map_zero,eq_comm,Int.cast_eq_zero,sub_eq_zero] at ha
    exact ha
  have h₀ := he 0 0
  have h₁ := he 1 0
  have h₂ := he 0 1
  rcases l with ⟨e,b⟩
  rcases m with ⟨f,c⟩
  cases e <;> cases f <;> simp [Dir.offset,Dir.pull,Dir.push] at h₀ h₁ h₂ ⊢ <;> omega

theorem unique_subset {P Q : Finset Plane} {u : Field} (hu : Harmonic u)
    (hc : GlobalCover P u) (hi : Irredundant P u) (hd : GlobalCover Q u) :
    P ⊆ Q := by
  intro l hl
  have h := dense_on_each_plane hu hc hi (vanishes_product hd) hl
  rw [product,map_prod,prod_eq_zero_iff] at h
  obtain ⟨m,hm,he⟩ := h
  exact (eqn_rigid he).symm ▸ hm

theorem unique_cover {P Q : Finset Plane} {u : Field} (hu : Harmonic u)
    (hc : GlobalCover P u) (hi : Irredundant P u)
    (hd : GlobalCover Q u) (hj : Irredundant Q u) : P = Q :=
  Subset.antisymm (unique_subset hu hc hi hd) (unique_subset hu hd hj hc)

end
end Sparse3D.Algebraic
