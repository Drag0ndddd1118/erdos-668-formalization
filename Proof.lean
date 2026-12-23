import Erdos668

/-!
# Verification Entry Point for Erdős Problem #668

Checks the exact types and standard axiom dependencies (`[propext, Classical.choice, Quot.sound]`)
of the main theorems.
-/

open scoped EuclideanGeometry
open Erdos90 Erdos668

theorem verify_maxUnitDistances_four : maxUnitDistances 4 = 5 :=
  Erdos668.maxUnitDistances_four

theorem verify_erdos_668_four_points :
    ∃ a b c d : ℝ², dist a b = 1 ∧ dist a c = 1 ∧ dist b c = 1 ∧ dist b d = 1 ∧ dist c d = 1 ∧
      ({a, b, c, d} : Finset ℝ²).card = 4 ∧
      ∀ B : Finset ℝ², B.card = 4 →
        (unitDistNum B = maxUnitDistances 4 ↔ ∃ f : ℝ² ≃ᵢ ℝ², f '' {a, b, c, d} = B) :=
  Erdos668.erdos_668.variants.four_points

theorem verify_erdos_668_parts_ii :
    ¬ ∀ n : ℕ, 3 < n → ∃ A B : Finset ℝ², A.card = n ∧ B.card = n ∧
      unitDistNum A = maxUnitDistances n ∧ unitDistNum B = maxUnitDistances n ∧
      ¬ ∃ f : ℝ² ≃ᵢ ℝ², f '' A = B :=
  Erdos668.erdos_668.parts.ii

#print axioms Erdos668.maxUnitDistances_four
#print axioms Erdos668.erdos_668.variants.four_points
#print axioms Erdos668.erdos_668.parts.ii
