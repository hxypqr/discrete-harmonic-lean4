import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! # Centered lattice squares and simultaneous signs -/
noncomputable section
namespace PlanarHarmonic
open Finset Filter

abbrev Point := ℤ × ℤ
abbrev Field := Point → ℝ

def e₁ : Point := (1, 0)
def e₂ : Point := (0, 1)

def Harmonic (u : Field) : Prop :=
  ∀ x, u (x + e₁) + u (x - e₁) + u (x + e₂) + u (x - e₂) = 4 * u x

def Constant (u : Field) : Prop := ∀ x, u x = u 0

theorem Harmonic.shift {u : Field} (hu : Harmonic u) (c : ℝ) :
    Harmonic (fun x => u x - c) := by
  intro x
  dsimp
  linarith [hu x]

theorem Harmonic.flip {u : Field} (hu : Harmonic u) (c : ℝ) :
    Harmonic (fun x => c - u x) := by
  intro x
  dsimp
  linarith [hu x]

theorem Harmonic.diff {u : Field} (hu : Harmonic u) (h : Point) :
    Harmonic (fun x => u (x+h) - u x) := by
  intro x
  dsimp
  rw [add_right_comm x e₁, add_right_comm x e₂, sub_add_eq_add_sub x e₁, sub_add_eq_add_sub x e₂]
  linarith [hu (x+h), hu x]

def rad (x : Point) : ℕ := x.1.natAbs + x.2.natAbs

@[simp] theorem rad_zero : rad 0 = 0 := rfl

theorem rad_add (x y : Point) : rad (x+y) ≤ rad x + rad y := by
  simp only [rad, Prod.fst_add, Prod.snd_add]
  omega

theorem rad_sub (x y : Point) : rad (x-y) ≤ rad x + rad y := by
  simp only [rad, Prod.fst_sub, Prod.snd_sub]
  omega

def square (n : ℕ) : Finset Point := Icc (-(n:ℤ)) n ×ˢ Icc (-(n:ℤ)) n

@[simp] theorem mem_square (x : Point) (n : ℕ) :
    x ∈ square n ↔ x.1.natAbs ≤ n ∧ x.2.natAbs ≤ n := by
  simp only [square, mem_product, mem_Icc]
  omega

theorem square_mono {n m : ℕ} (h : n ≤ m) : square n ⊆ square m := by
  intro x hx
  rw [mem_square] at hx ⊢
  omega

@[simp] theorem card_square (n : ℕ) : #(square n) = (2*n+1)^2 := by
  simp only [square, card_product, Int.card_Icc, sq]
  congr 1 <;> omega

def diamond (n : ℕ) : Finset Point := (square n).filter (fun x => rad x ≤ n)

@[simp] theorem mem_diamond (x : Point) (n : ℕ) : x ∈ diamond n ↔ rad x ≤ n := by
  simp only [diamond, mem_filter, mem_square, rad]
  omega

def count (n : ℕ) (P : Point → Prop) [DecidablePred P] : ℕ := #((square n).filter P)

theorem count_le (n : ℕ) (P : Point → Prop) [DecidablePred P] : count n P ≤ (2*n+1)^2 := by
  rw [← card_square]
  exact card_filter_le _ _

def Many (c : ℝ) (n : ℕ) (P : Point → Prop) [DecidablePred P] : Prop :=
  c * (2*n+1 : ℝ)^2 ≤ count n P

theorem Many.weaken {P : Point → Prop} [DecidablePred P] {n : ℕ} {c d : ℝ}
    (h : Many c n P) (hd : d ≤ c) : Many d n P :=
  le_trans (mul_le_mul_of_nonneg_right hd (sq_nonneg _)) h

def Both (u : Field) (a b c : ℝ) (n : ℕ) : Prop :=
  Many c n (fun x => u x < a) ∧ Many c n (fun x => b < u x)

def Common (u : Field) (a b c : ℝ) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, Both u a b c n

def Density (n : ℕ) (P : Point → Prop) [DecidablePred P] : ℝ :=
  count n P / (2*n+1 : ℝ)^2

theorem many_iff {c : ℝ} {n : ℕ} {P : Point → Prop} [DecidablePred P] :
    Many c n P ↔ c ≤ Density n P :=
  (le_div_iff₀ (by positivity : (0:ℝ) < (2*n+1:ℝ)^2)).symm

theorem density_le_one (n : ℕ) (P : Point → Prop) [DecidablePred P] : Density n P ≤ 1 := by
  unfold Density
  rw [div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast count_le n P

theorem Common.limsup {u : Field} {a b c : ℝ} (h : Common u a b c) :
    c ≤ Filter.limsup (fun n => min (Density n (fun x => u x < a))
      (Density n (fun x => b < u x))) atTop := by
  apply le_limsup_of_frequently_le
  · rw [frequently_atTop]
    intro N
    obtain ⟨n,hn,ha,hb⟩ := h N
    exact ⟨n,hn,le_min (many_iff.mp ha) (many_iff.mp hb)⟩
  · exact ⟨1, eventually_map.mpr (Eventually.of_forall fun n =>
      le_trans (min_le_left _ _) (density_le_one n _))⟩

theorem diagonal {u : Field} {c : ℝ} (h : ∀ a b : ℝ, a ≤ b → Common u a b c) :
    ∃ R : ℕ → ℕ, StrictMono R ∧ ∀ j : ℕ, Both u (-(j:ℝ)) j c (R j) := by
  choose f hf using fun j N : ℕ => h (-(j:ℝ)) j (by linarith [Nat.cast_nonneg (α:=ℝ) j]) N
  let R : ℕ → ℕ := Nat.rec (f 0 0) (fun j r => f (j+1) (r+1))
  refine ⟨R, strictMono_nat_of_lt_succ fun j => (hf (j+1) (R j+1)).1, ?_⟩
  intro j
  cases j with
  | zero => exact (hf 0 0).2
  | succ j => exact (hf (j+1) (R j+1)).2

theorem sparse_one_side {u : Field} {c ε : ℝ} (hc : ε < c)
    (h : ¬Constant u → Common u 0 0 c)
    (hs : ∀ᶠ n in atTop, Many (1-ε) n (fun x => 0 ≤ u x)) : Constant u := by
  by_contra hne
  obtain ⟨N,hN⟩ := eventually_atTop.1 hs
  obtain ⟨n,hn,hneg,_⟩ := h hne N
  have he : count n (fun x => u x < 0) + count n (fun x => 0 ≤ u x) = (2*n+1)^2 := by
    simpa only [count, not_lt, card_square] using
      card_filter_add_card_filter_not (s:=square n) (fun x => u x < 0)
  have hc' : (count n (fun x => u x < 0) : ℝ) + count n (fun x => 0 ≤ u x) = (2*n+1:ℝ)^2 := by
    exact_mod_cast he
  have hpos := hN n hn
  unfold Many at hneg hpos
  nlinarith [mul_pos (sub_pos.mpr hc) (by positivity : 0 < (2*n+1:ℝ)^2)]
end PlanarHarmonic
