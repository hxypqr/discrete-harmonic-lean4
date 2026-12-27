import Sparse3D.Basic
import Sparse3D.Recurrence

/-! The exact single-plane part of Theorem 3.3, using the actual six-neighbour
operator. The geometric step from an algebraic support to a plane is separate. -/
namespace Sparse3D

def SupportedOnPlane (u : Field) (b : ℤ) : Prop :=
  ∀ x y z : ℤ, x - y ≠ b → u (x,y,z) = 0

def planeExtension (b : ℤ) (f : ℤ → ℤ → ℂ) : Field :=
  fun p => if p.1 - p.2.1 = b then f p.2.1 p.2.2 else 0

def PlaneRecurrences (f : ℤ → ℤ → ℂ) : Prop :=
  (∀ n z, f (n+1) z = -f n z) ∧ (∀ n, VerticalRecurrence (f n))

theorem planeExtension_on (b n z : ℤ) (f : ℤ → ℤ → ℂ) :
    planeExtension b f (n+b,n,z) = f n z := by simp [planeExtension]

theorem planeExtension_supported (b : ℤ) (f : ℤ → ℤ → ℂ) :
    SupportedOnPlane (planeExtension b f) b := by
  intro x y z h
  simp [planeExtension, h]

theorem planeExtension_eq_of_supported {u : Field} {b : ℤ}
    (hu : SupportedOnPlane u b) :
    planeExtension b (fun n z => u (n+b,n,z)) = u := by
  funext p
  rcases p with ⟨x,y,z⟩
  by_cases h : x-y=b
  · have hx : y+b=x := by omega
    simp [planeExtension, h, hx]
  · simp [planeExtension, h, hu x y z h]

theorem planeRecurrences_of_harmonic {u : Field} {b : ℤ}
    (hu : Harmonic u) (hs : SupportedOnPlane u b) :
    PlaneRecurrences (fun n z => u (n+b,n,z)) := by
  constructor
  · intro n z
    have h := hu (n+b+1,n,z)
    have h₁ : u (n+b+1+1,n,z)=0 := hs _ _ _ (by omega)
    have h₂ : u (n+b+1,n-1,z)=0 := hs _ _ _ (by omega)
    have h₃ : u (n+b+1,n,z+1)=0 := hs _ _ _ (by omega)
    have h₄ : u (n+b+1,n,z-1)=0 := hs _ _ _ (by omega)
    have h₅ : u (n+b+1,n,z)=0 := hs _ _ _ (by omega)
    have he : n+b+1 = (n+1)+b := by omega
    simp only [HarmonicAt, adjacency, add_sub_cancel_right, h₁, h₂, h₃, h₄,
      h₅, zero_add, add_zero, mul_zero] at h
    dsimp
    rw [← he]
    linear_combination h
  · intro n z
    have h := hu (n+b,n,z)
    have h₁ : u (n+b+1,n,z)=0 := hs _ _ _ (by omega)
    have h₂ : u (n+b-1,n,z)=0 := hs _ _ _ (by omega)
    have h₃ : u (n+b,n+1,z)=0 := hs _ _ _ (by omega)
    have h₄ : u (n+b,n-1,z)=0 := hs _ _ _ (by omega)
    simpa only [HarmonicAt, adjacency, h₁, h₂, h₃, h₄, zero_add] using h

theorem harmonic_planeExtension {b : ℤ} {f : ℤ → ℤ → ℂ}
    (hf : PlaneRecurrences f) : Harmonic (planeExtension b f) := by
  rintro ⟨x,y,z⟩
  have hprev : f (y-1) z = -f y z := by
    have h := hf.1 (y-1) z
    simp only [sub_add_cancel] at h
    linear_combination h
  by_cases h₀ : x-y=b
  · have h₁ : x+1-y≠b := by omega
    have h₂ : x-1-y≠b := by omega
    have h₃ : x-(y+1)≠b := by omega
    have h₄ : x-(y-1)≠b := by omega
    simpa [HarmonicAt, adjacency, planeExtension, h₀, h₁, h₂, h₃, h₄]
      using hf.2 y z
  · by_cases h₁ : x-y=b+1
    · have he₁ : x-1-y=b := by omega
      have he₂ : x-(y+1)=b := by omega
      have hn₁ : x+1-y≠b := by omega
      have hn₂ : x-(y-1)≠b := by omega
      simp [HarmonicAt, adjacency, planeExtension, h₀, he₁, he₂, hn₁, hn₂, hf.1]
    · by_cases h₂ : x-y=b-1
      · have he₁ : x+1-y=b := by omega
        have he₂ : x-(y-1)=b := by omega
        have hn₁ : x-1-y≠b := by omega
        have hn₂ : x-(y+1)≠b := by omega
        simp [HarmonicAt, adjacency, planeExtension, h₀, he₁, he₂, hn₁, hn₂, hprev]
      · have hn₁ : x+1-y≠b := by omega
        have hn₂ : x-1-y≠b := by omega
        have hn₃ : x-(y+1)≠b := by omega
        have hn₄ : x-(y-1)≠b := by omega
        simp [HarmonicAt, adjacency, planeExtension, h₀, hn₁, hn₂, hn₃, hn₄]

/-- An exact equivalence: off-plane cancellation is included in harmonicity. -/
theorem harmonic_planeExtension_iff (b : ℤ) (f : ℤ → ℤ → ℂ) :
    Harmonic (planeExtension b f) ↔ PlaneRecurrences f := by
  constructor
  · intro h
    simpa only [planeExtension_on] using
      planeRecurrences_of_harmonic h (planeExtension_supported b f)
  · exact harmonic_planeExtension

theorem alternating_of_step {f : ℤ → ℂ} (hf : ∀ n, f (n+1) = -f n) :
    ∀ n, f n = (-1 : ℂ)^n * f 0 := by
  intro n
  induction n using Int.induction_on with
  | zero => simp
  | succ n hn => rw [hf, hn, zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]; ring
  | pred n hn =>
    have hs := hf (-(n : ℤ)-1)
    simp only [sub_add_cancel] at hs
    rw [hn] at hs
    rw [zpow_sub_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    simp only [inv_neg, inv_one]
    linear_combination hs

theorem planeRecurrences_alternating {f : ℤ → ℤ → ℂ} (hf : PlaneRecurrences f) :
    ∀ n z, f n z = (-1 : ℂ)^n * f 0 z := by
  intro n z
  exact alternating_of_step (f := fun m => f m z) (fun m => hf.1 m z) n

/-- Single-plane classification with a general characteristic root. -/
theorem singlePlane_classification {u : Field} {b : ℤ}
    (hu : Harmonic u) (hs : SupportedOnPlane u b)
    {lam : ℂ} (hne : lam ≠ 0) (hroot : lam + lam⁻¹ = 6) (hdist : lam ≠ lam⁻¹) :
    ∃ A B : ℂ, ∀ n z : ℤ,
      u (n+b,n,z) = (-1 : ℂ)^n * (A*lam^z + B*(lam⁻¹)^z) := by
  have hf := planeRecurrences_of_harmonic hu hs
  obtain ⟨A,B,hAB⟩ := (verticalRecurrence_iff_modes hne hroot hdist).mp (hf.2 0)
  refine ⟨A,B,?_⟩
  intro n z
  rw [planeRecurrences_alternating hf n z]
  exact congrArg (fun w => (-1 : ℂ)^n * w) (hAB z)

noncomputable def characteristicPlaneMode (b : ℤ) (A B : ℂ) : Field :=
  planeExtension b (fun n z => (-1 : ℂ)^n *
    (A*characteristicRoot^z + B*(characteristicRoot⁻¹)^z))

theorem characteristicPlaneMode_harmonic (b : ℤ) (A B : ℂ) :
    Harmonic (characteristicPlaneMode b A B) := by
  apply harmonic_planeExtension
  constructor
  · intro n z
    dsimp
    rw [zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    ring
  · intro n z
    have h := verticalRecurrence_modes characteristicRoot_ne_zero
      characteristicRoot_equation A B z
    dsimp
    linear_combination (-1 : ℂ)^n * h

theorem characteristicPlaneMode_supported (b : ℤ) (A B : ℂ) :
    SupportedOnPlane (characteristicPlaneMode b A B) b :=
  planeExtension_supported b _

/-- Full single-plane classification for the concrete three-dimensional operator. -/
theorem harmonic_supportedOnPlane_iff (u : Field) (b : ℤ) :
    (Harmonic u ∧ SupportedOnPlane u b) ↔
      ∃ A B : ℂ, u = characteristicPlaneMode b A B := by
  constructor
  · rintro ⟨hu,hs⟩
    obtain ⟨A,B,hAB⟩ := singlePlane_classification hu hs characteristicRoot_ne_zero
      characteristicRoot_equation characteristicRoot_distinct
    refine ⟨A,B,?_⟩
    rw [← planeExtension_eq_of_supported hs]
    have hfun : (fun n z => u (n+b,n,z)) =
        (fun n z => (-1 : ℂ)^n*(A*characteristicRoot^z+B*(characteristicRoot⁻¹)^z)) := by
      funext n z
      exact hAB n z
    rw [hfun]
    rfl
  · rintro ⟨A,B,rfl⟩
    exact ⟨characteristicPlaneMode_harmonic b A B,
      characteristicPlaneMode_supported b A B⟩

theorem singlePlane_zero_iff {u : Field} {b : ℤ}
    (hu : Harmonic u) (hs : SupportedOnPlane u b) (n z : ℤ) :
    u (n+b,n,z) = 0 ↔ u (b,0,z) = 0 := by
  have h := planeRecurrences_alternating (planeRecurrences_of_harmonic hu hs) n z
  rw [h]
  simp [zpow_ne_zero n (by norm_num : (-1 : ℂ) ≠ 0)]

/-- For a nonzero plane-supported harmonic field, at most one whole horizontal
line is missing. This proves the paper's density corollary after the plane reduction. -/
theorem singlePlane_missingLine_subsingleton {u : Field} {b : ℤ}
    (hu : Harmonic u) (hs : SupportedOnPlane u b) (hne : u ≠ 0) :
    {z : ℤ | u (b,0,z) = 0}.Subsingleton := by
  have hf := planeRecurrences_of_harmonic hu hs
  have hg : (fun z => u (0+b,0,z)) ≠ 0 := by
    intro hz
    apply hne
    funext p
    rcases p with ⟨x,y,z⟩
    by_cases hxy : x-y=b
    · have hx : x=y+b := by omega
      rw [hx]
      have halt := planeRecurrences_alternating hf y z
      have hzero : u (b,0,z) = 0 := by simpa using congrFun hz z
      simpa [hzero] using halt
    · exact hs x y z hxy
  simpa only [zero_add] using verticalRecurrence_zeroSet_subsingleton (hf.2 0) hg

end Sparse3D
