import PlanarHarmonic.Normalized
import Mathlib

/-! # Simple random walk statements used in the finite-scale supplement

The three propositions below are explicit specializations of Lawler and Limic,
Random Walk: A Modern Introduction. They are independent of the global
one-sided Liouville reduction. They are not added to the environment as axioms.
-/
noncomputable section
namespace PlanarHarmonic.RandomWalk
open Real Finset Filter Metric

def mean (f : Field) (x : Point) :=
  (f (x+e₁) + f (x-e₁) + f (x+e₂) + f (x-e₂))/4

/-- Transition probability from 0 to z, using the symmetric step distribution. -/
def transition : ℕ → Field
  | 0 => fun z => if z = 0 then 1 else 0
  | n+1 => mean (transition n)

def partialPotential (z : Point) (N : ℕ) :=
  ∑ n ∈ range N, (transition n 0 - transition n z)

-- The simple walk is bipartite. Its potential series is not absolutely
-- summable for opposite parity, so an unordered tsum would be incorrect.
def potential (z : Point) := limUnder atTop (partialPotential z)

def euclidean (z : Point) := √(radiusSq z)

/-- Theorem 4.4.4, simple random walk in dimension two. The difference
series is interpreted as in (4.15), in chronological order. -/
def PotentialAsymptotic : Prop :=
  (∀ z : Point, Tendsto (partialPotential z) atTop (nhds (potential z))) ∧
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ z, R ≤ euclidean z →
      |potential z - ((2/π)*log (euclidean z) + (2*eulerMascheroniConstant+log 8)/π)| ≤
        C/(euclidean z)^2

/-- Discrete-time observables propagated until killing at the first exit.
The test f is evaluated at step n. At step zero it records either interior
occupation or immediate exit, as chosen below. -/
def killed (D : Finset Point) (f : Field) : ℕ → Field
  | 0 => f
  | n+1 => fun x => if x ∈ D then mean (killed D f n) x else 0

def green (D : Finset Point) (x y : Point) :=
  ∑' n : ℕ, killed D (fun v => if v ∈ D ∧ v = y then 1 else 0) n x

def exitLaw (D : Finset Point) (x z : Point) :=
  ∑' n : ℕ, killed D (fun v => if v ∉ D ∧ v = z then 1 else 0) n x

/-- Proposition 4.6.2(b), equation (4.28). Time zero is included in
the definition of exit, so the formula also applies outside D. -/
def KilledGreen : Prop :=
  ∀ (D : Finset Point) (x y : Point),
    green D x y = (∑' z : Point, exitLaw D x z * potential (z-y)) - potential (x-y)

def scaled (n : ℕ) (x : Point) : ℝ × ℝ := (x.1/n,x.2/n)

def thick (n : ℕ) (U : Set (ℝ × ℝ)) (x : Point) : Prop :=
  ∃ y : Point, scaled n y ∈ U ∧ rad (x-y) ≤ 1

/-- Theorem 6.3.9 for the four-neighbor walk. The ambient field encodes
the data on U_n and its outer vertex boundary. The equation is imposed
only in U_n. -/
def Harnack : Prop :=
  ∀ U K : Set (ℝ × ℝ), IsOpen U → IsConnected U → IsCompact K → K ⊆ U →
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ 0 < N ∧ ∀ n ≥ N, ∀ f : Field,
      (∀ z, thick n U z → 0 ≤ f z) →
      (∀ z, scaled n z ∈ U → mean f z = f z) →
      ∀ x y, scaled n x ∈ K → scaled n y ∈ K → f x ≤ C * f y

theorem harmonic_mean {v : Field} (h : Harmonic v) (x : Point) : mean v x = v x := by
  rw [mean,h];ring

theorem scaled_norm {n : ℕ} (x : Point) :
    dist (scaled n x) 0 = max (x.1.natAbs:ℝ) (x.2.natAbs:ℝ) / n := by
  rw [dist_zero_right,scaled,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),←Int.cast_abs,←Int.cast_abs,
    ←Int.natCast_natAbs,←Int.natCast_natAbs,Int.cast_natCast,Int.cast_natCast]
  exact max_div_div_right (Nat.cast_nonneg (α:=ℝ) n) _ _

theorem interior {n : ℕ} (hn : 36 ≤ n) {x : Point}
    (hx : thick n (ball 0 (1/12)) x) : x ∈ square (n/9) := by
  obtain ⟨y,hy,hy'⟩ := hx
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [mem_ball,scaled_norm,div_lt_iff₀ hn',max_lt_iff] at hy
  have hu : 12*y.1.natAbs < n := by
    exact_mod_cast (by linarith : (12:ℝ)*y.1.natAbs < n)
  have hv : 12*y.2.natAbs < n := by
    exact_mod_cast (by linarith : (12:ℝ)*y.2.natAbs < n)
  rw [mem_square]
  simp only [rad,Prod.fst_sub,Prod.snd_sub] at hy'
  omega

theorem inner {n : ℕ} (hn : 0 < n) {x : Point} (hx : x ∈ square (n/16)) :
    scaled n x ∈ closedBall 0 (1/16) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [mem_closedBall,scaled_norm,div_le_iff₀ hn',max_le_iff]
  rw [mem_square] at hx
  have hu : (16:ℝ)*x.1.natAbs ≤ n := by exact_mod_cast (by omega : 16*x.1.natAbs ≤ n)
  have hv : (16:ℝ)*x.2.natAbs ≤ n := by exact_mod_cast (by omega : 16*x.2.natAbs ≤ n)
  constructor <;> linarith

/-- Harnack specialization in the growth-chain proof, including the margin
needed to keep the outer boundary inside the nonnegative square. -/
theorem Harnack.transfer (H : Harnack) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ n ≥ N, ∀ (v : Field) (m : ℝ),
      (∀ z ∈ square (n/9), mean v z = v z) → v 0 ≤ 0 →
      (∀ z ∈ square (n/9), -m ≤ v z) →
      ∀ x ∈ square (n/16), |v x| ≤ C*m := by
  let U := ball (0 : ℝ × ℝ) (1/12)
  let K := closedBall (0 : ℝ × ℝ) (1/16)
  have hcon : IsConnected U := (convex_ball _ _).isConnected
    ⟨_,mem_ball_self (by norm_num : (0:ℝ)<1/12)⟩
  obtain ⟨C,N,hC,hN,h⟩ := H U K isOpen_ball hcon (isCompact_closedBall _ _)
    (closedBall_subset_ball (by norm_num))
  refine ⟨C+1,max 36 N,by positivity,?_⟩
  intro n hn v m hv h₀ hm x hx
  have hn' : 36 ≤ n := (max_le_iff.mp hn).1
  have hm' : 0 ≤ m := by linarith [hm 0 (by simp)]
  have hu (z : Point) (hz : thick n U z) : 0 ≤ v z + m := by
    linarith [hm z (interior hn' hz)]
  have hh (z : Point) (hz : scaled n z ∈ U) : mean (fun z => v z+m) z = v z+m := by
    have ht := hv z (interior hn' ⟨z,hz,by simp⟩)
    unfold mean at *
    linarith
  have hi := h n ((max_le_iff.mp hn).2) (fun z => v z+m) hu hh x 0
    (inner (by omega) hx) (inner (by omega) (by simp))
  have hb := hm x (square_mono (by omega : n/16 ≤ n/9) hx)
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

/-- The exact coefficient and logarithmic normalization used in the annulus argument. -/
theorem PotentialAsymptotic.logarithmic (H : PotentialAsymptotic) :
    ∃ B : ℝ, 0 < B ∧ ∀ z, |potential z - (2/π)*log (1+euclidean z)| ≤ B := by
  obtain ⟨_,C,R,hC,hR,H⟩ := H
  obtain ⟨m,hm⟩ := exists_nat_gt (max R 1)
  let f (z : Point) := |potential z - (2/π)*log (1+euclidean z)|
  obtain ⟨y,_,hy⟩ := (square m).exists_max_image f ⟨0,by simp⟩
  let b := (2*eulerMascheroniConstant+log 8)/π
  refine ⟨max (f y) (C+|b|+(2/π)*log 2),lt_max_of_lt_right
    (by have := Real.log_pos (by norm_num : (1:ℝ)<2);positivity),?_⟩
  intro z
  by_cases hz : z ∈ square m
  · exact (hy _ hz).trans (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  have hsize : (m:ℝ) ≤ euclidean z := by
    unfold euclidean radiusSq
    rw [Real.le_sqrt (by positivity) (by positivity)]
    rw [mem_square] at hz
    push Not at hz
    by_cases h : z.1.natAbs ≤ m
    · have he : (m:ℝ) ≤ |(z.2:ℝ)| := by
        rw [←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]; exact_mod_cast (hz h).le
      nlinarith [sq_abs (z.2:ℝ),sq_nonneg (z.1:ℝ)]
    · have he : (m:ℝ) ≤ |(z.1:ℝ)| := by
        rw [←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]; exact_mod_cast (lt_of_not_ge h).le
      nlinarith [sq_abs (z.1:ℝ),sq_nonneg (z.2:ℝ)]
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp (hm.trans_le hsize)
  have hr := H z h₁.le
  have hc : C/(euclidean z)^2 ≤ C := div_le_self hC.le (one_le_pow₀ h₂.le)
  have h₃ := Real.log_le_log (hR.trans h₁) (show euclidean z ≤ 1+euclidean z by linarith)
  have h₄ := Real.log_le_log (by linarith : 0 < 1+euclidean z)
    (show 1+euclidean z ≤ 2*euclidean z by linarith)
  rw [Real.log_mul (by norm_num) (by linarith)] at h₄
  have hp : 0 ≤ 2/π := by positivity
  change |potential z - (2/π)*log (1+euclidean z)| ≤ _
  change |potential z - (2/π*log (euclidean z) + b)| ≤ _ at hr
  rw [abs_le] at hr ⊢
  constructor <;> linarith only [hr,hc,mul_le_mul_of_nonneg_left h₃ hp,
    mul_le_mul_of_nonneg_left h₄ hp,le_abs_self b,neg_le_abs b]

end PlanarHarmonic.RandomWalk
