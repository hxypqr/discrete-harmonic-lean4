import Sparse3D.Basic

/-! Sparse Laurent rows. A coefficient vector whose first n moments
vanish has at least n+1 nonzero entries. Elimination of a single exponent
at a time replaces the determinant of the Vandermonde matrix. -/
namespace Sparse3D.Blowup
open Finset
noncomputable section

theorem moment_bound (n : ℕ) (S : Finset ℤ) (c : ℤ → ℂ) (m : ℤ)
    (hm : m ∈ S) (hn : c m ≠ 0)
    (hv : ∀ k : ℕ, k < n → ∑ j ∈ S, c j * (j:ℂ)^k = 0) :
    n < S.card := by
  induction n generalizing S c with
  | zero => exact card_pos.mpr ⟨m,hm⟩
  | succ n ih =>
    obtain ⟨b,hb,hne⟩ : ∃ b ∈ S, b ≠ m := by
      by_contra! h
      have he : S = {m} := by
        ext j
        rw [mem_singleton]
        exact ⟨h j,fun hj => hj.symm ▸ hm⟩
      exact hn (by simpa [he] using hv 0 (by omega))
    let d (j : ℤ) := c j * ((j:ℂ)-b)
    have hn' : d m ≠ 0 := mul_ne_zero hn (sub_ne_zero.mpr (by exact_mod_cast hne.symm))
    have h (k : ℕ) (hk : k < n) : ∑ j ∈ S.erase b, d j * (j:ℂ)^k = 0 := by
      have hsum := sum_erase_add S (fun j => d j * (j:ℂ)^k) hb
      rw [show d b * (b:ℂ)^k = 0 by simp [d],add_zero] at hsum
      rw [hsum]
      calc
        _ = (∑ j ∈ S, c j * (j:ℂ)^(k+1)) - b * (∑ j ∈ S, c j * (j:ℂ)^k) := by
          rw [mul_sum,← sum_sub_distrib]
          refine sum_congr rfl fun j _ => ?_
          unfold d
          rw [pow_succ]
          ring
        _ = 0 := by rw [hv _ (by omega),hv _ (by omega),mul_zero,sub_zero]
    have hi := ih _ d (mem_erase.mpr ⟨hne.symm,hm⟩) hn' h
    rw [card_erase_of_mem hb] at hi
    omega

end
end Sparse3D.Blowup
