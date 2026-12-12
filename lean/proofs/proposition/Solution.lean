import Target
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

private theorem layer_identity (b : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n+2), b k / (2 : ℝ)^k) + b (n+2) / (2 : ℝ)^(n+1) =
      b 0 / 3 + (2*b 0+b 1)/3 +
        (∑ k ∈ Finset.range (n+1), (b (k+1)+b (k+2))/(3*(2 : ℝ)^(k+1))) +
          b (n+2)/(3*(2 : ℝ)^n) := by
  induction n with
  | zero =>
    simp [Finset.sum_range_succ]
    ring
  | succ n ih =>
    simp only [show n+1+2=n+2+1 by omega]
    rw [Finset.sum_range_succ (f := fun k => b k/(2 : ℝ)^k),
      Finset.sum_range_succ (f := fun k => (b (k+1)+b (k+2))/(3*(2 : ℝ)^(k+1)))]
    have hExpansion : (2 : ℝ)^(n+1) = (2 : ℝ)^n*2 := pow_succ _ _
    have hExpansion' : (2 : ℝ)^(n+2) = (2 : ℝ)^n*4 := by rw [pow_add]; norm_num
    simp only [show n+1+1=n+2 by omega, show n+1+2=n+2+1 by omega] at *
    rw [hExpansion] at ih
    rw [hExpansion,hExpansion']
    have hDelta :
        b (n+2)/((2 : ℝ)^n*4) + b (n+2+1)/((2 : ℝ)^n*4) -
          b (n+2)/((2 : ℝ)^n*2) =
        (b (n+2)+b (n+2+1))/(3*((2 : ℝ)^n*4)) +
          b (n+2+1)/(3*((2 : ℝ)^n*2)) - b (n+2)/(3*(2 : ℝ)^n) := by
      field_simp
      ring
    linear_combination ih + hDelta

private theorem layer_geometric (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), (1 : ℝ)/(3*2^(k+1))) + 1/(3*(2 : ℝ)^(n+1)) = 1/3 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hSplit : (1 : ℝ)/(3*2^(n+1+1)) + 1/(3*2^(n+1+1)) = 1/(3*2^(n+1)) := by
      rw [pow_succ]
      ring
    linarith

theorem cube_weighted_layers (l : ℕ) (b : ℕ → ℝ) (hl : 2 ≤ l)
    (hLast : b l ≤ 1/2) (hFirst : b 0 ≤ 3/4) (hPair : 2*b 0+b 1 ≤ 2)
    (hAdjacent : ∀ k : ℕ, 1 ≤ k → k < l → b k+b (k+1) ≤ 1) :
    (∑ k ∈ Finset.range l, b k/(2 : ℝ)^k) + b l/(2 : ℝ)^(l-1) ≤ 5/4 := by
  let n := l-2
  have hn : l = n+2 := by dsimp [n]; omega
  rw [hn] at hLast hAdjacent ⊢
  rw [show n+2-1=n+1 by omega, layer_identity]
  have hSum : (∑ k ∈ Finset.range (n+1), (b (k+1)+b (k+2))/(3*(2 : ℝ)^(k+1))) ≤
      ∑ k ∈ Finset.range (n+1), (1 : ℝ)/(3*2^(k+1)) := by
    apply Finset.sum_le_sum
    intro k hk
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hk' := Finset.mem_range.mp hk
    exact hAdjacent (k+1) (by omega) (by omega)
  have hTerminal : b (n+2)/(3*(2 : ℝ)^n) ≤ (1 : ℝ)/(3*2^(n+1)) := by
    calc
      _ ≤ (1/2 : ℝ)/(3*(2 : ℝ)^n) := div_le_div_of_nonneg_right hLast (by positivity)
      _ = _ := by rw [pow_succ]; ring
  linarith [layer_geometric n]

theorem wishpool_solution : wishpool_target_prop := cube_weighted_layers
