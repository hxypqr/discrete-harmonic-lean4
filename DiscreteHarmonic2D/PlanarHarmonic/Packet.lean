import PlanarHarmonic.CriticalTilt
import Mathlib

/-! # Finite oscillation of a nearly monochromatic profile
The segment identities apply without any diophantine condition.
-/
noncomputable section
namespace PlanarHarmonic.Packet
open Real Finset
set_option maxHeartbeats 850000

theorem trig_sum (φ θ : ℝ) (L : ℕ) :
    |(∑ i ∈ range L, cos (φ+i*θ)) * sin θ| ≤ 2 := by
  let f : ℕ → ℝ := fun i => sin (φ+i*θ) + sin (φ+i*θ-θ)
  have aux (i : ℕ) : f (i+1) - f i = 2 * (cos (φ+i*θ) * sin θ) := by
    unfold f
    rw [Nat.cast_add_one,add_mul,one_mul,←add_assoc,add_sub_cancel_right,
      sin_add (φ+i*θ),sin_sub]
    ring
  have ht := sum_range_sub f L
  simp_rw [aux] at ht
  rw [←Finset.mul_sum,←Finset.sum_mul] at ht
  have hs (i : ℕ) : |f i| ≤ 2 := by
    unfold f
    exact (abs_add_le _ _).trans ((add_le_add (abs_sin_le_one _) (abs_sin_le_one _)).trans_eq
      (by norm_num))
  have hh := (abs_sub (f L) (f 0)).trans (add_le_add (hs L) (hs 0))
  rw [←ht,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hh
  linarith

theorem trig_sq_sum (φ θ : ℝ) (L : ℕ) :
    |(2*(∑ i ∈ range L, cos (φ+i*θ)^2)-L) * sin θ| ≤ 1 := by
  let f : ℕ → ℝ := fun i => sin (2*(φ+i*θ)-θ)
  have aux (i : ℕ) : f (i+1) - f i = 2 * ((2*cos (φ+i*θ)^2-1) * sin θ) := by
    unfold f
    rw [show 2*(φ+(↑(i+1):ℝ)*θ)-θ = 2*(φ+i*θ)+θ by push_cast;ring,
      sin_add (2*(φ+i*θ)),sin_sub,cos_two_mul]
    ring
  have ht := sum_range_sub f L
  simp_rw [aux] at ht
  rw [←Finset.mul_sum,←Finset.sum_mul,Finset.sum_sub_distrib,←Finset.mul_sum,sum_const,
    card_range,nsmul_eq_mul,mul_one] at ht
  have hs (i : ℕ) : |f i| ≤ 1 := abs_sin_le_one _
  have hh := (abs_sub (f L) (f 0)).trans (add_le_add (hs L) (hs 0))
  rw [←ht,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  linarith

def trough (φ θ : ℝ) (L : ℕ) := (range L).filter (fun i : ℕ => cos (φ+i*θ) ≤ -1/8)

theorem trough_count (φ θ : ℝ) (L : ℕ) (hl : 100 ≤ L*|sin θ|) :
    L ≤ 8 * #(trough φ θ L) := by
  have h₀ : 0 < |sin θ| := pos_of_mul_pos_right (by linarith : 0 < L*|sin θ|) (by positivity)
  have h₁ := trig_sum φ θ L
  have h₂ := trig_sq_sum φ θ L
  rw [abs_mul] at h₁ h₂
  have hu : (∑ i ∈ range L, cos (φ+i*θ)) ≤ (L:ℝ)/50 := by
    apply (mul_le_mul_iff_left₀ h₀).mp
    linarith only [h₁,hl,mul_le_mul_of_nonneg_right
      (le_abs_self (∑ i ∈ range L, cos (φ+i*θ))) h₀.le]
  have hv : (L:ℝ)*49/100 ≤ ∑ i ∈ range L, cos (φ+i*θ)^2 := by
    apply (mul_le_mul_iff_left₀ h₀).mp
    linarith only [h₂,hl,mul_le_mul_of_nonneg_right
      (neg_le_abs (2*(∑ i ∈ range L, cos (φ+i*θ)^2)-L)) h₀.le]
  have h : (∑ i ∈ range L, cos (φ+i*θ)^2) ≤
      ∑ i ∈ range L, (cos (φ+i*θ) + 1/6 + if cos (φ+i*θ) ≤ -1/8 then (2:ℝ) else 0) := by
    apply sum_le_sum
    intro i _
    have hb := cos_le_one (φ+i*θ)
    split
    · nlinarith [neg_one_le_cos (φ+i*θ)]
    · rename_i hn
      nlinarith [mul_nonneg (sub_nonneg.mpr hb)
        (sub_nonneg.mpr (le_of_not_ge hn : -1/8 ≤ cos (φ+i*θ)))]
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,sum_const,card_range,nsmul_eq_mul,sum_const,
    nsmul_eq_mul] at h
  unfold trough
  exact_mod_cast (by linarith : (L:ℝ) ≤ 8 * ↑(#((range L).filter
    fun i : ℕ => cos (φ+i*θ) ≤ -1/8)))

/-- A fixed-frequency comparison on a common segment of translates.
The comparison amplitude and phase may depend on the basepoint. -/
def Wave (g : Field) (L : ℕ) : Prop :=
  ∃ (e : ℕ → Point) (θ : ℝ), 100 ≤ L*|sin θ| ∧ (∀ i < L, rad (e i) ≤ L) ∧
    ∀ z ∈ square (13*L), ∃ A φ : ℝ, 1/2 ≤ A ∧
      ∀ i : ℕ, i < L → |g (z+e i) - A*cos (φ+i*θ)| ≤ 1/100

def Nodes (g : Field) (L : ℕ) : Prop :=
  ∃ e : ℕ → Point, (∀ i < L, rad (e i) ≤ L) ∧
    ∀ z ∈ square (13*L), L ≤ 8 * #((range L).filter
      (fun i => g (z+e i) ≤ -1/20))

theorem Wave.nodes {g : Field} {L : ℕ} (hw : Wave g L) : Nodes g L := by
  obtain ⟨e,θ,hl,he,h⟩ := hw
  refine ⟨e,he,?_⟩
  intro z hz
  obtain ⟨A,φ,ha,hf⟩ := h z hz
  apply (trough_count φ θ L hl).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro i hi
  obtain ⟨hi,hc⟩ := mem_filter.mp hi
  apply mem_filter.mpr
  exact ⟨hi,by nlinarith [(abs_le.mp (hf i (mem_range.mp hi))).2,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha) (sub_nonpos.mpr hc)]⟩

theorem Nodes.count {g : Field} {L : ℕ} (hn : Nodes g L) (hL : 0 < L) :
    (1/72 : ℝ)*(↑(3*L : ℕ) : ℝ)^2 ≤ #(localNeg g (3*L)) := by
  obtain ⟨e,he,h⟩ := hn
  let V := fun z : Point => (range L).filter (fun i => g (z+e i) ≤ -1/20)
  let T := fun z : Point => (V z).image (fun i => (z+e i,i))
  have hs (z) (hz : z ∈ square L) : L ≤ 8 * #(T z) := by
    have hi : Function.Injective (fun i => (z+e i,i)) := fun _ _ h => congrArg Prod.snd h
    unfold T
    rw [card_image_of_injective _ hi]
    exact h _ (square_mono (by omega : L ≤ 13*L) hz)
  have hd : (↑(square L) : Set Point).PairwiseDisjoint T := by
    intro x _ y _ hne
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨j,_,hij⟩ := mem_image.mp hq
    have h' := Prod.mk.inj hij
    have he : j = i := h'.2
    subst j
    exact hne (add_right_cancel h'.1).symm
  have ht : (square L).biUnion T ⊆ localNeg g (3*L) ×ˢ range L := by
    intro p hp
    obtain ⟨z,hz,hp⟩ := mem_biUnion.mp hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨hi,hneg⟩ := mem_filter.mp hi
    refine mem_product.mpr ⟨mem_filter.mpr ⟨(mem_diamond _ _).mpr ?_,by linarith⟩,hi⟩
    apply (rad_add _ _).trans
    have h₁ := he i (mem_range.mp hi)
    rw [mem_square] at hz
    unfold rad at *
    omega
  have h₁ := sum_le_sum hs
  have h₂ := card_le_card ht
  rw [card_biUnion hd,card_product,card_range] at h₂
  rw [sum_const,card_square,smul_eq_mul,←Finset.mul_sum] at h₁
  have hv := h₁.trans (Nat.mul_le_mul_left _ h₂)
  rw [←mul_assoc] at hv
  have hk : L^2 ≤ 8 * #(localNeg g (3*L)) :=
    (Nat.pow_le_pow_left (by omega : L ≤ 2*L+1) 2).trans (Nat.le_of_mul_le_mul_right hv hL)
  have hk' : (L:ℝ)^2 ≤ 8 * #(localNeg g (3*L)) := by exact_mod_cast hk
  push_cast
  linarith only [hk']

theorem Nodes.targets {g : Field} {L : ℕ} (hn : Nodes g L) (hL : 0 < L)
    (a b : Bool) :
    ∃ z ∈ square (14*L), beyond (3*L) a z.1 ∧ beyond (3*L) b z.2 ∧ 1/20 ≤ |g z| := by
  obtain ⟨e,he,h⟩ := hn
  let v := fun (d : Bool) => if d then 13*(L:ℤ) else -(13*(L:ℤ))
  let t := (v a,v b)
  have ht : t ∈ square (13*L) := by
    rw [mem_square]
    unfold t v
    dsimp only
    split_ifs <;> omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #((range L).filter (fun i => g (t+e i) ≤ -1/20))
    from by have := h t ht;omega)
  obtain ⟨hi,hg⟩ := mem_filter.mp hi
  have hr := he i (mem_range.mp hi)
  refine ⟨t+e i,?_,?_,?_,by linarith [neg_le_abs (g (t+e i))]⟩
  all_goals
    simp only [mem_square,beyond,t,v,Prod.fst_add,Prod.snd_add,rad] at *
    split_ifs <;> omega

theorem Nodes.alternative {g : Field} {L s A : ℕ} {p : ℝ} (hn : Nodes g L)
    (hp : 0 < p) (hL : 0 < L) (hs : 14*L ≤ s) (hA : (s:ℝ) ≤ A*p*(L:ℝ)^2) :
    (1/72 : ℝ)*(↑(3*L : ℕ) : ℝ)^2 ≤ #(localNeg g (3*L)) ∧
      ∀ a b : Bool, ∃ z ∈ square s, beyond (3*L) a z.1 ∧ beyond (3*L) b z.2 ∧
        radiusSq z ≤ ((100*A+100:ℕ):ℝ)*(↑(3*L : ℕ) : ℝ)^2 ∧
        exp (-(p/(32*s)*(((100*A+100:ℕ):ℝ)*(↑(3*L : ℕ) : ℝ)^2))) ≤ |g z| := by
  refine ⟨hn.count hL,?_⟩
  intro a b
  obtain ⟨z,hz,h₁,h₂,h₃⟩ := hn.targets hL a b
  refine ⟨z,square_mono hs hz,h₁,h₂,?_,le_trans ?_ h₃⟩
  · have aux {i : ℤ} (hi : i.natAbs ≤ 14*L) : (i:ℝ)^2 ≤ (14*(L:ℝ))^2 := by
      rw [← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      rw [←Int.cast_abs,←Int.natCast_natAbs, Int.cast_natCast]
      exact_mod_cast hi
    rw [mem_square] at hz
    unfold radiusSq
    push_cast
    linarith only [aux hz.1,aux hz.2,mul_nonneg (Nat.cast_nonneg (α:=ℝ) A) (sq_nonneg (L:ℝ)),
      sq_nonneg (L:ℝ)]
  · have hs' : 0 < (s:ℝ) := by exact_mod_cast (by omega : 0 < s)
    rw [exp_neg,←one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    refine le_trans ?_ (Real.add_one_le_exp _)
    push_cast
    rw [← sub_le_iff_le_add,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [hA,hs',mul_nonneg hp.le (sq_nonneg (L:ℝ))]

open Critical Filter

/-- Single missing regular-wave estimate. The critical and nonspectral sectors
are outside the quantified range. A whole sign-density statement is not needed. -/
def RegularEstimate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A B : ℕ,
    ∀ (p : ℝ) (s : ℕ), 0 < s → 0 < p → p ≤ 140 → (B:ℝ) ≤ p*s →
      ∃ L : ℕ, 0 < L ∧ 14*L ≤ s ∧ (s:ℝ) ≤ A*p*(L:ℝ)^2 ∧
      ∀ (u b : ℝ) (g : Field), p/256 ≤ |u|+|b| → |u|+|b| ≤ 8*p →
        Regular ε u b → Equation u b g → Critical.Envelope p s g → Wave g L

theorem oscillation (hw : RegularEstimate) :
    ∃ (η : ℝ) (K B : ℕ), 0 < η ∧ 12 ≤ B ∧ Oscillation η K B := by
  obtain ⟨ε,η,D,hε,hη,H⟩ := critical_density
  obtain ⟨A,B,h⟩ := hw ε hε
  refine ⟨min η (1/72),100*A+100,12+B+140*D,lt_min hη (by norm_num),by omega,?_⟩
  intro p s hs hp ht hb
  have hs' : D ≤ s := by
    have hh : (D:ℝ) ≤ s := by
      push_cast at hb
      linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) s),
        Nat.cast_nonneg (α:=ℝ) B]
    exact_mod_cast hh
  obtain ⟨L,hL,hL',hA,hg⟩ := h p s hs hp ht ((Nat.cast_le.mpr (by omega : B ≤ 12+B+140*D)).trans hb)
  refine ⟨3*L,by omega,by omega,?_⟩
  intro q g _ hlo hhi he h₁ h₂
  have he' : Equation (q e₁) (q e₂) g := by
    intro i j
    simpa only [e₁,e₂,Prod.mk_add_mk,Prod.mk_sub_mk,sub_zero,add_zero] using he (i,j)
  by_cases hr : Regular ε (q e₁) (q e₂)
  · have hq := (hg _ _ g hlo hhi hr he' ⟨h₁,h₂⟩).nodes.alternative hp hL hL' hA
    exact Or.inr ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans hq.1,hq.2⟩
  · exact Or.inl ((mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      (H p _ _ s g hs' hp ht hhi he' ⟨h₁,h₂⟩ hr))

theorem planar_of_regular (hw : RegularEstimate) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : Field, Harmonic u →
      (¬Constant u → (∀ a b : ℝ, a ≤ b →
        c ≤ limsup (fun n => min (Density n (fun z => u z < a))
          (Density n (fun z => b < u z))) atTop) ∧
        (∃ R : ℕ → ℕ, StrictMono R ∧ ∀ j : ℕ, Both u (-(j:ℝ)) j c (R j))) ∧
      ((∀ᶠ n in atTop, Many (1-c/2) n (fun x => 0 ≤ u x)) → Constant u) := by
  obtain ⟨η,K,B,hη,hB,ho⟩ := oscillation hw
  exact planar_of_oscillation hη hB ho

end PlanarHarmonic.Packet
