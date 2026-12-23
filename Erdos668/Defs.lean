import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Erdős Problem #668: Core Definitions and Metric Invariance

Core metric-geometry definitions matching `FormalConjectures/ErdosProblems/90.lean` and
`FormalConjectures/ErdosProblems/668.lean`:
- `ℝ²` (`EuclideanSpace ℝ (Fin 2)`)
- `unitDistNum s`: number of unordered pairs in `s.sym2` at distance `1`
- `Erdos90.unitDistanceCounts n` and `Erdos90.maxUnitDistances n`
- Invariance of `unitDistNum` under isometric equivalences `X ≃ᵢ Y`.
-/

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open scoped EuclideanGeometry Finset

/-- The number of pairs of points of a finite set `s` in a metric space that are distance `1`
apart (matching `FormalConjecturesForMathlib.Geometry.Metric.unitDistNum`). -/
noncomputable def unitDistNum {X : Type*} [MetricSpace X] (s : Finset X) : ℕ :=
  #{p ∈ s.sym2 | dist p.out.1 p.out.2 = 1}

lemma dist_sym2_out {X : Type*} [MetricSpace X] (x y : X) :
    dist (s(x, y)).out.1 (s(x, y)).out.2 = dist x y := by
  have h : s((s(x, y)).out.1, (s(x, y)).out.2) = s(x, y) := Quot.out_eq (s(x, y))
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, dist_comm]

lemma dist_sym2_map_out {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X ≃ᵢ Y) (p : Sym2 X) :
    dist (p.map f).out.1 (p.map f).out.2 = dist p.out.1 p.out.2 := by
  refine Sym2.ind (fun x y => ?_) p
  change dist (s(f x, f y)).out.1 (s(f x, f y)).out.2 = dist (s(x, y)).out.1 (s(x, y)).out.2
  rw [dist_sym2_out, dist_sym2_out, f.dist_eq]

open Classical in
/-- The number of unit-distance pairs of a finite set of `n` points is at most `(n).choose 2`. -/
theorem unitDistNum_le_choose_two {X : Type*} [MetricSpace X] (s : Finset X) :
    unitDistNum s ≤ (#s).choose 2 := by
  rw [unitDistNum, ← Sym2.card_image_offDiag]
  refine Finset.card_le_card fun p hp => ?_
  obtain ⟨hps, hpd⟩ := Finset.mem_filter.mp hp
  rw [← Finset.image_diag_union_image_offDiag (s := s), Finset.mem_union] at hps
  rcases hps with h | h
  · obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨-, rfl⟩ : _ ∧ x = y := Finset.mem_diag.mp hxy
    dsimp [Function.uncurry] at hpd
    change dist (s(x, x)).out.1 (s(x, x)).out.2 = 1 at hpd
    rw [dist_sym2_out, dist_self] at hpd
    norm_num at hpd
  · exact h

/-- `unitDistNum` is invariant under isometric equivalences. -/
theorem unitDistNum_image_isometryEquiv {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [DecidableEq X] [DecidableEq Y] (f : X ≃ᵢ Y) (s : Finset X) :
    unitDistNum (s.image f) = unitDistNum s := by
  classical
  unfold unitDistNum
  symm
  refine Finset.card_bij (fun p _ => p.map f) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hps, hpd⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [Finset.mem_sym2_iff] at hps ⊢
      intro y hy
      rw [Sym2.mem_map] at hy
      rcases hy with ⟨x, hx, rfl⟩
      exact Finset.mem_image_of_mem f (hps x hx)
    · rw [dist_sym2_map_out, hpd]
  · intro p₁ _ p₂ _ h
    exact Sym2.map.injective f.injective h
  · intro q hq
    obtain ⟨hqs, hqd⟩ := Finset.mem_filter.mp hq
    refine ⟨q.map f.symm, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [Finset.mem_sym2_iff] at hqs ⊢
        intro x hx
        rw [Sym2.mem_map] at hx
        rcases hx with ⟨y, hy, rfl⟩
        have hy' : y ∈ s.image f := hqs y hy
        rcases Finset.mem_image.mp hy' with ⟨x', hx', rfl⟩
        simpa using hx'
      · rw [dist_sym2_map_out, hqd]
    · refine Sym2.ind (fun y₁ y₂ => ?_) q
      simp

/-- Helper 2D point constructor `pt x y = (x, y) ∈ ℝ²`. -/
noncomputable def pt (x y : ℝ) : ℝ² := WithLp.toLp 2 ![x, y]

@[simp] lemma pt_ofLp_zero (x y : ℝ) : (pt x y).ofLp 0 = x := rfl
@[simp] lemma pt_ofLp_one (x y : ℝ) : (pt x y).ofLp 1 = y := rfl

lemma ext_pt {p q : ℝ²} (h0 : p.ofLp 0 = q.ofLp 0) (h1 : p.ofLp 1 = q.ofLp 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

namespace Erdos90

/-- The set of all possible unit-distance counts for configurations of `n` points in `ℝ²`. -/
noncomputable def unitDistanceCounts (n : ℕ) : Set ℕ :=
  {unitDistNum points | (points : Finset ℝ²) (_ : points.card = n)}

theorem unitDistanceCounts_bddAbove (n : ℕ) : BddAbove (unitDistanceCounts n) := by
  refine ⟨n.choose 2, ?_⟩
  rintro _ ⟨points, rfl, rfl⟩
  exact unitDistNum_le_choose_two points

theorem unitDistanceCounts_nonempty (n : ℕ) : (unitDistanceCounts n).Nonempty := by
  classical
  let A : Finset ℝ² := (Finset.range n).image (fun k : ℕ => pt (2 * (k : ℝ)) 0)
  have hcard : A.card = n := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range n
    · intro i j hij
      dsimp at hij
      have h0 : (pt (2 * (i : ℝ)) 0).ofLp 0 = (pt (2 * (j : ℝ)) 0).ofLp 0 :=
        congrArg (fun p => p.ofLp 0) hij
      simp only [pt_ofLp_zero] at h0
      have hcast : (i : ℝ) = (j : ℝ) := by linarith
      exact Nat.cast_injective hcast
  exact ⟨unitDistNum A, A, hcard, rfl⟩

/-- The maximum number of unit distances determined by any set of `n` points in the plane. -/
noncomputable def maxUnitDistances (n : ℕ) : ℕ :=
  sSup (unitDistanceCounts n)

theorem unitDistNum_le_maxUnitDistances (A : Finset ℝ²) :
    unitDistNum A ≤ maxUnitDistances A.card :=
  le_csSup (unitDistanceCounts_bddAbove A.card) ⟨A, rfl, rfl⟩

theorem maxUnitDistances_eq_of_witness_of_upper (n m : ℕ)
    (hwit : ∃ A : Finset ℝ², A.card = n ∧ unitDistNum A = m)
    (hup : ∀ B : Finset ℝ², B.card = n → unitDistNum B ≤ m) :
    maxUnitDistances n = m := by
  rcases hwit with ⟨A, hAcard, hAnum⟩
  apply le_antisymm
  · refine csSup_le (unitDistanceCounts_nonempty n) ?_
    rintro _ ⟨B, rfl, rfl⟩
    exact hup B rfl
  · rw [← hAnum, ← hAcard]
    exact unitDistNum_le_maxUnitDistances A

end Erdos90
