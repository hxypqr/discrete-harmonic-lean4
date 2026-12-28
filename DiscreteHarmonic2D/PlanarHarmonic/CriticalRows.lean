import PlanarHarmonic.CriticalMix
import PlanarHarmonic.Normalized

/-! # Negative nodes in witness rows
Use adjacent pairs and high forward differences, with weak signs allowed.
-/
noncomputable section
namespace PlanarHarmonic.Critical
open Real Finset
set_option maxHeartbeats 850000

def bad (g : Rows) (n : ℕ) (i : ℤ) : Finset ℤ :=
  (Icc (-(6*(n:ℤ))) (6*n)).filter (fun j => g i j < 0)

/-- On every pair on which g is nonnegative, x has weakly alternating signs. -/
def Alternates (g x : Rows) : Prop :=
  ∀ i j, 0 ≤ g i j → 0 ≤ g i (j+1) → x i j * x i (j+1) ≤ 0

theorem enough_nodes {x g : Rows} (ha : Alternates g x) {n : ℕ} {i j : ℤ}
    (hj : j.natAbs ≤ 2*n) (hb : #(bad g n i) ≤ n) (a : ℝ) :
    ∃ f : ℕ → ℕ, (∀ k l, k < l → l < n → f k < f l) ∧
      (∀ k, k < n → 0 ≤ f k ∧ f k < 4*n) ∧
      ∀ k, k < n → 0 ≤ (-1:ℝ)^(n+k) * (a * x i (j-4*n+f k)) := by
  let m := fun k : ℕ => j-4*n+2*k
  let P := fun k : ℕ => 0 ≤ g i (m k) ∧ 0 ≤ g i (m k+1)
  let F := range (2*n)
  let G := F.filter P
  let B := F.filter (fun k => ¬ P k)
  let φ := fun k => if g i (m k) < 0 then m k else m k + 1
  have limits (k : ℕ) : φ k = m k ∨ φ k = m k + 1 := by unfold φ;split <;> simp
  have hB : #B ≤ #(bad g n i) := by
    apply card_le_card_of_injOn φ
    · intro k hk
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hk
      have hh := mem_range.mp h₁
      have hlim := limits k
      unfold m at hlim
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr (by omega),?_⟩
      unfold φ
      split
      · assumption
      · exact lt_of_not_ge fun hnn => h₂ ⟨by linarith,hnn⟩
    · intro k _ l _ he
      have h₁ := limits k
      have h₂ := limits l
      unfold m at h₁ h₂
      omega
  have hcard : #G + #B = 2*n :=
    (card_filter_add_card_filter_not (s:=F) P).trans (card_range _)
  have hg : n ≤ #G := by omega
  let w := fun k : ℕ => if hk : k < #G then G.orderEmbOfFin rfl ⟨k,hk⟩ else 0
  have hw (k : ℕ) (hk : k < n) : w k ∈ G := by
    unfold w;rw [dif_pos (hk.trans_le hg)]
    exact G.orderEmbOfFin_mem rfl _
  let c := fun k : ℕ => (-1:ℝ)^(n+k)*a
  let f := fun k => if 0 ≤ c k * x i (m (w k)) then 2*w k else 2*w k + 1
  have lim (k) : 2*w k ≤ f k ∧ f k ≤ 2*w k + 1 := by unfold f;split <;> omega
  refine ⟨f,?_,?_,?_⟩
  · intro k l hkl hl
    have hm : w k < w l := by
      unfold w
      rw [dif_pos (hkl.trans_le (hl.trans_le hg).le),dif_pos (hl.trans_le hg)]
      exact (G.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hkl)
    exact lt_of_le_of_lt (lim k).2 (lt_of_lt_of_le (by omega) (lim l).1)
  · intro k hk
    have hh := mem_range.mp (mem_filter.mp (hw k hk)).1
    have := lim k
    omega
  · intro k hk
    obtain ⟨hu,hv⟩ := (mem_filter.mp (hw k hk)).2
    have hmul := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (c k)) (ha i _ hu hv)
    rw [←mul_assoc]
    change 0 ≤ c k * _
    unfold f
    split
    · rename_i h
      simpa only [m,Nat.cast_mul,Nat.cast_ofNat] using h
    · rename_i h
      have hpos : 0 ≤ c k * x i (m (w k)+1) := by
        by_contra! h'
        have := mul_pos_of_neg_of_neg (lt_of_not_ge h) h'
        linarith only [this,hmul]
      simpa [m,add_assoc] using hpos

theorem count_row {x g : Rows} (ha : Alternates g x) {n : ℕ} (hn : 0 < n)
    {i j : ℤ} (hj : j.natAbs ≤ 2*n) (hw : 1/4 ≤ |x i j|)
    (hd : ∀ k : ℤ, k.natAbs ≤ 6*n → |(step^[n] x) i k| ≤ exp (-9*n)) :
    n ≤ #(bad g n i) := by
  by_contra! hb
  obtain ⟨a,ha₁,ha₂⟩ : ∃ a : ℝ, |a| = 1 ∧ a*x i j = |x i j| := by
    rcases le_total 0 (x i j) with h|h
    · exact ⟨1,by simp,by simp [abs_of_nonneg h]⟩
    · exact ⟨-1,by simp,by simp [abs_of_nonpos h]⟩
  obtain ⟨f,hf,hf',hf''⟩ := enough_nodes ha hj hb.le a
  let F := a • (fun m : ℕ => x i (j-4*n+m))
  have hfwd (k : ℕ) (_ : 0 ≤ k) (hk : k+n ≤ 4*n) : diff n F k ≤ exp (-9*n) := by
    unfold F diff
    rw [fwdDiff_iter_const_smul, Pi.smul_apply,smul_eq_mul]
    change a * diff n (fun m : ℕ => x i (j-4*n+m)) k ≤ _
    rw [diff_eq]
    apply (le_abs_self _).trans
    rw [abs_mul,ha₁,one_mul]
    exact hd _ (by omega)
  have h := alternating_endpoint (exp_pos _).le F (Nat.zero_le (4*n)) (by omega) hfwd
    f hf hf' hf''
  simp only [F,Pi.smul_apply,smul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,sub_add_cancel,ha₂] at h
  rw [←exp_add,show -9*(n:ℝ)+4*n = -(5*n) by ring,exp_neg,←one_div] at h
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have e : 4 < exp (5*n) := by linarith [Real.add_one_le_exp (5*n)]
  exact (one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<4) e).not_ge (hw.trans h)

theorem lift_witness {δ : ℝ} {x y : Rows} (H : Chain δ x y) (h : |x 0 0| = 1)
    (hv : ∀ i j, |y i j| ≤ 2*(|x i j|+|x (i-1) j|)) (r : ℕ) :
    ∃ i j : ℤ, (i = -(r:ℤ) ∨ i = -(r:ℤ)-1) ∧ j.natAbs ≤ r ∧ 1/4 ≤ |x i j| := by
  by_contra! hn
  let F := Icc (-(r:ℤ)-1) (-r:ℤ) ×ˢ Icc (-(r:ℤ)) r
  have hf : F.Nonempty := ⟨(-(r:ℤ),0),by simp [F]⟩
  obtain ⟨⟨i,j⟩,hp,hm⟩ := F.exists_max_image (fun z => |x z.1 z.2|) hf
  simp only [F,mem_product,mem_Icc] at hp hm
  have hj := hn i j (by omega) (by omega)
  have hh : Box x y (-(r:ℤ)) 0 r (4*|x i j|) := by
    intro k hk
    have h₁ := hm (-(r:ℤ),k) (by dsimp;omega)
    have h₂ := hm (-(r:ℤ)-1,k) (by dsimp;omega)
    dsimp only at h₁ h₂
    constructor <;> linarith [abs_nonneg (x i j),hv (-(r:ℤ)) k]
  have h' := (H.propagate r hh).1
  rw [neg_add_cancel,h] at h'
  linarith

theorem row_family {δ : ℝ} {x y g : Rows} (H : Chain δ x y) (ha : Alternates g x)
    (h : |x 0 0| = 1) (hv : ∀ i j, |y i j| ≤ 2*(|x i j|+|x (i-1) j|))
    {n N : ℕ} (hn : 0 < n) (hN : 4 ≤ δ*N*(exp (-13))^2)
    (hB : ∀ i j : ℤ, i ≤ 0 → i.natAbs ≤ n*(N+8) → j.natAbs ≤ n*(N+8) → |x i j| ≤ exp n)
    (r : ℕ) (hr : r < n) :
    ∃ i : ℤ, (i = -(2*(r:ℤ)) ∨ i = -(2*(r:ℤ))-1) ∧ n ≤ #(bad g n i) := by
  obtain ⟨i,j,hi,hj,hw⟩ := lift_witness H h hv (2*r)
  push_cast at hi
  refine ⟨i,hi,count_row ha hn (by omega : j.natAbs ≤ 2*n) hw ?_⟩
  have hb : Box x y (i-↑(n*N)) 0 (6*n+n*(N+1)) (4*exp n) := by
    intro k hk
    rw [Nat.mul_add,Nat.mul_one] at hk
    have h₁ := hB (i-↑(n*N)) k (by omega) (by rw [Nat.mul_add];omega) (by rw [Nat.mul_add];omega)
    have h₂ := hB (i-↑(n*N)-1) k (by omega) (by rw [Nat.mul_add];omega) (by rw [Nat.mul_add];omega)
    constructor <;> linarith [hv (i-↑(n*N)) k,exp_pos (n:ℝ)]
  have h' := H.smooth_iterate (exp_pos _) hN n (6*n) hb
  rw [sub_add_cancel,←exp_nat_mul] at h'
  intro k hk
  apply (h' k (by omega)).1.trans
  rw [mul_left_comm,←exp_add]
  have e : 4 ≤ exp (3*n) := by
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith [Real.add_one_le_exp (3*n)]
  refine (mul_le_mul_of_nonneg_right e (exp_pos _).le).trans_eq ?_
  rw [←exp_add]
  congr 1
  ring

theorem count_family {δ : ℝ} {x y : Rows} (H : Chain δ x y)
    {g : Field} (P : ℤ → ℤ → Point)
    (hin : ∀ i j i' j', P i j = P i' j' → i = i' ∧ j = j')
    (hrad : ∀ i j, rad (P i j) = i.natAbs + j.natAbs)
    (ha : Alternates (fun i j => g (P i j)) x)
    (h : |x 0 0| = 1) (hv : ∀ i j, |y i j| ≤ 2*(|x i j|+|x (i-1) j|))
    {n N s : ℕ} (hn : 0 < n) (hs : 8*n ≤ s) (hN : 4 ≤ δ*N*(exp (-13))^2)
    (hB : ∀ i j : ℤ, i ≤ 0 → i.natAbs ≤ n*(N+8) → j.natAbs ≤ n*(N+8) → |x i j| ≤ exp n) :
    n^2 ≤ #(localNeg g s) := by
  let G := fun i j => g (P i j)
  choose! u hu using row_family H ha h hv hn hN hB
  let T := fun r => (bad G n (u r)).image (P (u r))
  have hT (r) (hr : r ∈ range n) : n ≤ #(T r) := by
    have hi : Function.Injective (P (u r)) := fun j j' h => (hin _ _ _ _ h).2
    unfold T; rw [card_image_of_injective _ hi]
    exact (hu r (mem_range.mp hr)).2
  have hd : (↑(range n) : Set ℕ).PairwiseDisjoint T := by
    intro r hr t ht hne
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    obtain ⟨j',_,he⟩ := mem_image.mp hp'
    have he' := (hin _ _ _ _ he).1
    have h₁ := (hu r (mem_range.mp hr)).1
    have h₂ := (hu t (mem_range.mp ht)).1
    omega
  have hh : (range n).biUnion T ⊆ localNeg g s := by
    intro p hp
    obtain ⟨r,hr,hp⟩ := mem_biUnion.mp hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    obtain ⟨hj₁,hj₂⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨(mem_diamond _ _).mpr ?_,hj₂⟩
    have hr' := mem_range.mp hr
    have hi := (hu r hr').1
    rw [hrad]
    rw [mem_Icc] at hj₁
    omega
  apply le_trans _ (card_le_card hh)
  rw [card_biUnion hd]
  simpa [sq] using (sum_le_sum hT : ∑ _r ∈ range n, n ≤ ∑ r ∈ range n, #(T r))

end PlanarHarmonic.Critical
