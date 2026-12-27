import Mathlib

/-! Counting the zeros of finite real recurrences without differentiating an
extension. The weighted backward differences preserve weak alternation,
losing exactly one sample. The roots may repeat. -/
namespace Sparse3D
namespace Zeros
noncomputable section
def D (c : ℝ) (f : ℤ → ℝ) (t : ℤ) : ℝ := c*f t - f (t+1)

def applyRoots : List ℝ → (ℤ → ℝ) → (ℤ → ℝ)
  | [], f => f
  | c :: cs, f => applyRoots cs (D c f)

lemma forward {P : ℤ → Prop} {x y : ℤ} (hxy : x ≤ y) (hx : P x)
    (step : ∀ t, x ≤ t → t < y → P t → P (t+1)) : P y := by
  induction y, hxy using Int.leInduction with
  | base => exact hx
  | succ t ht ih =>
    exact step t ht (by omega) (ih fun z hz hzt => step z hz (by omega))

lemma step_sign {c s : ℝ} (hc : 0 < c) (f : ℤ → ℝ) (x y : ℤ)
    (h : x < y) (hx : 0 ≤ s*f x) (hy : s*f y ≤ 0) :
    ∃ t : ℤ, (x ≤ t ∧ t < y) ∧ 0 ≤ s*D c f t := by
  by_contra! bad
  have a : 0 < s*f (x+1) := by
    have hb := bad x ⟨le_rfl,h⟩
    unfold D at hb
    nlinarith [mul_nonneg hc.le hx]
  have b : 0 < s*f y := by
    apply forward (P:=fun z => 0 < s*f z) (x:=x+1) (by omega) a
    intro t ht hty hh
    have hb := bad t ⟨by omega,hty⟩
    unfold D at hb
    nlinarith [mul_pos hc hh]
  exact (not_lt.mpr hy) b

def Alt (n : ℕ) (a b : ℤ) (f : ℤ → ℝ) : Prop :=
  ∃ x : Fin (n+1) → ℤ, StrictMono x ∧ ∀ i, a ≤ x i ∧ x i ≤ b ∧
    0 ≤ (-1:ℝ)^i.val * f (x i)

lemma Alt.step {n : ℕ} {a b : ℤ} {f : ℤ → ℝ} {c : ℝ}
    (h : Alt (n+1) a b f) (hc : 0 < c) : Alt n a (b-1) (D c f) := by
  obtain ⟨x,hx,hv⟩ := h
  have hm (i : Fin (n+1)) :=
    step_sign (s:=(-1:ℝ)^i.val) hc f (x i.castSucc) (x i.succ)
      (hx Fin.castSucc_lt_succ) (hv i.castSucc).2.2 (by
        have hh := (hv i.succ).2.2
        rw [Fin.val_succ,pow_succ] at hh
        linarith)
  choose y hy hz using hm
  refine ⟨y,?_,fun i => ⟨(hv i.castSucc).1.trans (hy i).1,?_,hz i⟩⟩
  · intro i j hij
    exact (hy i).2.trans_le ((hx.monotone (show i.succ ≤ j.castSucc from hij)).trans (hy j).1)
  · have := (hy i).2.trans_le (hv i.succ).2.1
    omega

lemma D_pos {c : ℝ} (hc : 0 < c) {f : ℤ → ℝ} {a b : ℤ}
    (hD : ∀ t, a ≤ t → t ≤ b-1 → D c f t = 0)
    {z : ℤ} (ha : a ≤ z) (hb : z ≤ b) (hp : 0 < f z) :
    ∀ y, a ≤ y → y ≤ b → 0 < f y := by
  intro y hya hyb
  rcases le_total z y with h|h
  · apply forward (P:=fun t => 0 < f t) h hp
    intro t ht hty hp
    have e := hD t (by omega) (by omega)
    unfold D at e
    linarith [mul_pos hc hp]
  · by_contra! bad
    have a : f z ≤ 0 := by
      apply forward (P:=fun t => f t ≤ 0) h bad
      intro t ht hty hp
      have e := hD t (by omega) (by omega)
      unfold D at e
      linarith [mul_nonpos_of_nonneg_of_nonpos hc.le hp]
    linarith

theorem vanishes (roots : List ℝ) (hc : ∀ c ∈ roots, 0 < c)
    (f : ℤ → ℝ) (a b : ℤ) (h : Alt roots.length a b f)
    (hr : ∀ t, a ≤ t → t ≤ b-(roots.length:ℤ) → applyRoots roots f t = 0) :
    ∀ z, a ≤ z → z ≤ b → f z = 0 := by
  induction roots generalizing f a b with
  | nil => simpa [applyRoots] using hr
  | cons c cs ih =>
    have hpos := hc c (List.mem_cons_self ..)
    have hd : ∀ t, a ≤ t → t ≤ b-1 → D c f t = 0 := by
      apply ih (fun x hx => hc x (List.mem_cons_of_mem _ hx)) _ _ _ (h.step hpos)
      intro t ht hb
      exact hr t ht (by simp only [List.length_cons]; omega)
    obtain ⟨x,_,hv⟩ := h
    have h0 := hv 0
    have h1 := hv (Fin.succ (0 : Fin (cs.length+1)))
    simp only [Fin.val_zero,Fin.val_succ,Nat.zero_add,pow_zero,pow_one,one_mul,neg_mul] at h0 h1
    intro z ha hb
    rcases lt_trichotomy (f z) 0 with hneg|he|hpos'
    · have hd' : ∀ t, a ≤ t → t ≤ b-1 → D c (-f) t = 0 := by
        intro t ht hb
        have he := hd t ht hb
        simp only [D,Pi.neg_apply] at he ⊢
        linear_combination -he
      have := D_pos hpos hd' ha hb (by simpa using hneg) _ h0.1 h0.2.1
      simp only [Pi.neg_apply] at this
      linarith [h0.2.2]
    · exact he
    · have := D_pos hpos hd ha hb hpos' _ h1.1 h1.2.1
      linarith [h1.2.2]

lemma zero_count (roots : List ℝ) (hc : ∀ c ∈ roots, 0 < c)
    {f : ℤ → ℝ} {a b : ℤ}
    (hr : ∀ t, a ≤ t → t ≤ b-(roots.length:ℤ) → applyRoots roots f t = 0)
    {z : ℤ} (ha : a ≤ z) (hb : z ≤ b) (hne : f z ≠ 0)
    (S : Finset ℤ) (hS : ∀ t ∈ S, a ≤ t ∧ t ≤ b ∧ f t = 0) :
    S.card < roots.length := by
  classical
  by_contra! h
  obtain ⟨T,hTS,ht⟩ := Finset.exists_subset_card_eq h
  have hz : z ∉ T := fun h => hne (hS z (hTS h)).2.2
  have sz : (insert z T).card = roots.length+1 := by rw [Finset.card_insert_of_notMem hz,ht]
  let x := (insert z T).orderEmbOfFin sz
  have hx (i : Fin (roots.length+1)) : x i ∈ insert z T :=
    (insert z T).orderEmbOfFin_mem sz i
  have hv (i) : a ≤ x i ∧ x i ≤ b ∧ (x i = z ∨ f (x i) = 0) := by
    rcases Finset.mem_insert.mp (hx i) with he|he
    · exact ⟨he ▸ ha,he ▸ hb,Or.inl he⟩
    · obtain ⟨h₁,h₂,h₃⟩ := hS _ (hTS he)
      exact ⟨h₁,h₂,Or.inr h₃⟩
  by_cases hp : ∀ i : Fin (roots.length+1), 0 ≤ (-1:ℝ)^i.val * f (x i)
  · have h : Alt roots.length a b f := ⟨x,x.strictMono,fun i =>
      ⟨(hv i).1,(hv i).2.1,hp i⟩⟩
    exact hne (vanishes roots hc f a b h hr z ha hb)
  push Not at hp
  obtain ⟨i,hi⟩ := hp
  have he : x i = z := (hv i).2.2.resolve_right (by intro h; simp [h] at hi)
  have h : Alt roots.length a b (-f) := by
    refine ⟨x,x.strictMono,fun j => ⟨(hv j).1,(hv j).2.1,?_⟩⟩
    rcases (hv j).2.2 with hj|hj
    · have hij := x.injective (he.trans hj.symm)
      subst j
      simpa using hi.le
    · simp [hj]
  have hneg (cs : List ℝ) (g : ℤ → ℝ) : applyRoots cs (-g) = -applyRoots cs g := by
    induction cs generalizing g with
    | nil => rfl
    | cons c cs ih =>
      have hn : D c (-g) = -D c g := by funext t; simp [D]; ring
      rw [applyRoots,hn,ih,applyRoots]
  have hr' : ∀ t, a ≤ t → t ≤ b-(roots.length:ℤ) → applyRoots roots (-f) t = 0 :=
    fun t ht ht' => by rw [hneg,Pi.neg_apply,hr t ht ht',neg_zero]
  exact hne (by simpa using vanishes roots hc (-f) a b h hr' z ha hb)

end
end Zeros
end Sparse3D
