import PlanarHarmonic.Symmetry

/-! # The complete single-shell estimate
Bound first the middle region with the stopped row recursion. A cap step
uses one interior equation and costs a factor at most seven.
-/
noncomputable section
namespace PlanarHarmonic
open Finset Real

variable {u : Field} {r k : ℕ} {L : ℝ}

theorem top_edge (hu : Ready u r k L) (hr : 128 ≤ r) (hk : 8*k ≤ r) (hl : 0 ≤ L)
    (i : ℕ) (hi : 2*k ≤ i) (hy : i+2*k ≤ r+k) :
    |row u (r+k) i| ≤ topCost r k L := by
  rcases le_total (r+k) (2*i) with h|h
  · exact right_half hu.harmonic hr hk hu.shell hl hu.inner h hy
  · have he := right_half hu.swap.harmonic hr hk hu.swap.shell hl hu.swap.inner
      (by omega : r+k ≤ 2*(r+k-i)) (by omega)
    rw [abs_row] at he ⊢
    rw [Function.comp_apply,Prod.swap_prod_mk,Nat.cast_sub (by omega : i ≤ r+k),
      sub_sub_cancel] at he
    exact he

theorem middle (hu : Ready u r k L) (hr : 128 ≤ r) (hk : 8*k ≤ r) (hl : 0 ≤ L)
    (x : Point) (hd : rad x ≤ r+k) (hs : x ∈ square (r-3*k)) :
    |u x| ≤ topCost r k L := by
  refine axis_symmetry ?_ hu x hd hs
  intro v hv i j hj ht hi
  by_cases hlo : i+j ≤ r
  · have he : rad ((i:ℤ),(j:ℤ)) ≤ r := by simpa [rad]
    exact (hv.inner _ he).trans
      ((le_mul_of_one_le_left hl (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 6) (n:=k))).trans
        (le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))))
  · have hh := layer_bound hv.harmonic hl hv.inner (top_edge hv hr hk hl)
      (by omega : r ≤ i+j) ht (by omega : 3*k ≤ i) (by omega)
    rw [abs_row,Nat.cast_add,add_sub_cancel_left] at hh
    exact hh

theorem cap_bound (hr : 128 ≤ r) (hk : 8*k ≤ r) (hl : 0 ≤ L)
    (n : ℕ) (hu : Ready u r k L)
    (x : Point) (hd : rad x ≤ r+k) (hs : x ∈ square (r-3*k+n)) :
    |u x| ≤ 7^n * topCost r k L := by
  induction n generalizing u x with
  | zero =>
    rw [pow_zero,one_mul]
    exact middle hu hr hk hl x hd hs
  | succ n ih =>
    let A := 7^n * topCost r k L
    have hA : 0 ≤ A := by unfold A topCost; positivity
    refine axis_symmetry ?_ hu x hd hs
    intro v hv i j hj ht hi
    have hm := hv.harmonic ((i:ℤ)-1,(j:ℤ))
    simp only [e₁,e₂,Prod.mk_add_mk,Prod.mk_sub_mk,sub_add_cancel,add_zero,sub_zero] at hm
    have aux (a b : ℤ) (hd : a.natAbs+b.natAbs ≤ r+k)
        (ha : a.natAbs ≤ r-3*k+n) (hb : b.natAbs ≤ r-3*k+n) : |v (a,b)| ≤ A :=
      ih hv (a,b) hd ((mem_square _ _).mpr ⟨ha,hb⟩)
    rw [pow_succ,mul_right_comm]
    change |v _| ≤ A*7
    by_cases hh : i ≤ r-3*k+n
    · exact (aux i j (by omega) (by omega) (by omega)).trans (by linarith)
    have h₁ := abs_le.mp (aux (i-1) j (by omega) (by omega) (by omega))
    have h₂ := abs_le.mp (aux (i-1-1) j (by omega) (by omega) (by omega))
    have h₃ := abs_le.mp (aux (i-1) (j+1) (by omega) (by omega) (by omega))
    have h₄ := abs_le.mp (aux (i-1) (j-1) (by omega) (by omega) (by omega))
    apply abs_le.mpr
    constructor <;> linarith only [h₁,h₂,h₃,h₄,hm]

theorem single_shell (hu : Harmonic u) (hr : 128 ≤ r)
    (hc : (count r (fun x => u x < 0) : ℝ) ≤ (r:ℝ)^2/256) :
    ∃ k : ℕ, 1 ≤ k ∧ r ≤ 32*k ∧ 8*k ≤ r ∧ ∀ L : ℝ, 0 ≤ L →
      (∀ x, rad x ≤ r → |u x| ≤ L) →
      ∀ x, rad x ≤ r+k → |u x| ≤ exp (67*k)*L := by
  obtain ⟨k,hk,hkr,hk',he⟩ := thin_shell hr hc
  refine ⟨k,hk,hkr,hk',?_⟩
  intro L hl hin x hx
  have hr' : (r:ℝ) ≤ 32*k := by exact_mod_cast hkr
  have hs : x ∈ square (r-3*k+4*k) := by
    rw [mem_square]; unfold rad at hx; omega
  refine (cap_bound hr hk' hl (4*k) ⟨hu,he,hin⟩ x hx hs).trans ?_
  unfold topCost
  have h₁ : (7:ℝ) ≤ exp 7 := by linarith [add_one_le_exp 7]
  have h₂ : (6:ℝ) ≤ exp 6 := by linarith [add_one_le_exp 6]
  calc
    _ ≤ (exp 7)^(4*k) * ((exp 6)^k*L*exp (r+k:ℝ)) := by gcongr
    _ = exp (((4*k:ℕ):ℝ)*7+k*6+(r+k))*L := by
        rw [←exp_nat_mul,←exp_nat_mul,exp_add (((4*k:ℕ):ℝ)*7+k*6), exp_add (((4*k:ℕ):ℝ)*7)];ring
    _ ≤ _ := by gcongr;push_cast;linarith

theorem shell_closed : ShellBound 67 128 := by
  intro u hu r hr hc
  obtain ⟨k,hk,_,hkr,h⟩ := single_shell hu hr hc
  exact ⟨k,hk,by omega,h⟩

end PlanarHarmonic
