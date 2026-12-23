import Erdos668.Isometry

/-!
# Exact 4-Point Unit-Distance Classification and Erdős Problem #668

Proves:
- `Erdos90.maxUnitDistances 4 = 5` (plus `0 = 0`, `1 = 0`, `2 = 1`, `3 = 3`);
- `Erdos668.erdos_668.variants.four_points`: up to congruence (`ℝ² ≃ᵢ ℝ²`), the canonical diamond
  is the unique 4-point configuration in `ℝ²` maximizing `unitDistNum`;
- `Erdos668.erdos_668.parts.ii`: disproves the claim that every `n > 3` admits at least two
  incongruent `n`-point extremal unit-distance configurations.
-/

open scoped EuclideanGeometry Finset

namespace Erdos668

open Erdos90

section SixPairs

/-- The 6 unordered off-diagonal pairs of 4 points `x₀, x₁, x₂, x₃`. -/
def pairsOfFour {X : Type*} [DecidableEq X] (x₀ x₁ x₂ x₃ : X) : Finset (Sym2 X) :=
  {s(x₀, x₁), s(x₀, x₂), s(x₀, x₃), s(x₁, x₂), s(x₁, x₃), s(x₂, x₃)}

lemma card_pairsOfFour {X : Type*} [DecidableEq X] {x₀ x₁ x₂ x₃ : X}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h03 : x₀ ≠ x₃)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    #(pairsOfFour x₀ x₁ x₂ x₃) = 6 := by
  dsimp [pairsOfFour]
  have m1 : s(x₀, x₁) ∉ ({s(x₀, x₂), s(x₀, x₃), s(x₁, x₂), s(x₁, x₃), s(x₂, x₃)} : Finset (Sym2 X)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; tauto
  have m2 : s(x₀, x₂) ∉ ({s(x₀, x₃), s(x₁, x₂), s(x₁, x₃), s(x₂, x₃)} : Finset (Sym2 X)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; tauto
  have m3 : s(x₀, x₃) ∉ ({s(x₁, x₂), s(x₁, x₃), s(x₂, x₃)} : Finset (Sym2 X)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; tauto
  have m4 : s(x₁, x₂) ∉ ({s(x₁, x₃), s(x₂, x₃)} : Finset (Sym2 X)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; tauto
  have m5 : s(x₁, x₃) ∉ ({s(x₂, x₃)} : Finset (Sym2 X)) := by
    simp only [Finset.mem_singleton, Sym2.eq_iff]; tauto
  rw [Finset.card_insert_of_notMem m1, Finset.card_insert_of_notMem m2,
      Finset.card_insert_of_notMem m3, Finset.card_insert_of_notMem m4,
      Finset.card_insert_of_notMem m5, Finset.card_singleton]

lemma mem_pairsOfFour_of_mem {X : Type*} [DecidableEq X] {x₀ x₁ x₂ x₃ u v : X}
    (hu : u ∈ ({x₀, x₁, x₂, x₃} : Set X)) (hv : v ∈ ({x₀, x₁, x₂, x₃} : Set X)) (huv : u ≠ v) :
    s(u, v) ∈ pairsOfFour x₀ x₁ x₂ x₃ := by
  dsimp [pairsOfFour]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
  all_goals try exact (huv rfl).elim
  all_goals (simp only [Sym2.eq_iff]; tauto)

lemma mem_pairsOfFour_cases {X : Type*} [DecidableEq X] {x₀ x₁ x₂ x₃ : X} {q : Sym2 X}
    (hq : q ∈ pairsOfFour x₀ x₁ x₂ x₃) :
    q = s(x₀, x₁) ∨ q = s(x₀, x₂) ∨ q = s(x₀, x₃) ∨
      q = s(x₁, x₂) ∨ q = s(x₁, x₃) ∨ q = s(x₂, x₃) := by
  simpa only [pairsOfFour, Finset.mem_insert, Finset.mem_singleton] using hq

lemma card_pairsOfThree {X : Type*} [DecidableEq X] {x₀ x₁ x₂ : X}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂) :
    #({s(x₀, x₁), s(x₀, x₂), s(x₁, x₂)} : Finset (Sym2 X)) = 3 := by
  have m1 : s(x₀, x₁) ∉ ({s(x₀, x₂), s(x₁, x₂)} : Finset (Sym2 X)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; tauto
  have m2 : s(x₀, x₂) ≠ s(x₁, x₂) := by
    rw [ne_eq, Sym2.eq_iff]; tauto
  rw [Finset.card_insert_of_notMem m1, Finset.card_pair m2]

lemma unitPairs_four_eq {X : Type*} [MetricSpace X] [DecidableEq X] (x₀ x₁ x₂ x₃ : X) :
    {p ∈ ({x₀, x₁, x₂, x₃} : Finset X).sym2 | dist p.out.1 p.out.2 = 1} =
      {p ∈ pairsOfFour x₀ x₁ x₂ x₃ | dist p.out.1 p.out.2 = 1} := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_sym2_iff]
  constructor
  · refine Sym2.ind (fun u v => ?_) p
    rintro ⟨huv, hd⟩
    refine ⟨?_, hd⟩
    rw [dist_sym2_out] at hd
    have hu : u ∈ ({x₀, x₁, x₂, x₃} : Set X) := by simpa using huv u (Sym2.mem_mk_left u v)
    have hv : v ∈ ({x₀, x₁, x₂, x₃} : Set X) := by simpa using huv v (Sym2.mem_mk_right u v)
    have hne : u ≠ v := by
      rintro rfl
      rw [dist_self] at hd
      norm_num at hd
    exact mem_pairsOfFour_of_mem hu hv hne
  · rintro ⟨hp6, hd⟩
    refine ⟨?_, hd⟩
    rcases mem_pairsOfFour_cases hp6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro w hw; rw [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> simp)

end SixPairs

/-- The canonical unit diamond `{a₀, b₀, c₀, d₀}` determines exactly `5` unit distances. -/
theorem unitDistNum_diamond : unitDistNum ({a₀, b₀, c₀, d₀} : Finset ℝ²) = 5 := by
  classical
  rw [unitDistNum, unitPairs_four_eq]
  have hsub : {p ∈ pairsOfFour a₀ b₀ c₀ d₀ | dist p.out.1 p.out.2 = 1} =
      (pairsOfFour a₀ b₀ c₀ d₀).erase (s(a₀, d₀)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hp, hd⟩
      refine ⟨?_, hp⟩
      rintro rfl
      rw [dist_sym2_out] at hd
      exact dist_a₀_d₀_ne_one hd
    · rintro ⟨hne, hp⟩
      refine ⟨hp, ?_⟩
      rcases mem_pairsOfFour_cases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [dist_sym2_out]; exact dist_a₀_b₀
      · rw [dist_sym2_out]; exact dist_a₀_c₀
      · exact (hne rfl).elim
      · rw [dist_sym2_out]; exact dist_b₀_c₀
      · rw [dist_sym2_out]; exact dist_b₀_d₀
      · rw [dist_sym2_out]; exact dist_c₀_d₀
  have hmem : s(a₀, d₀) ∈ pairsOfFour a₀ b₀ c₀ d₀ :=
    mem_pairsOfFour_of_mem (by simp) (by simp) a₀_ne_d₀
  rw [hsub, Finset.card_erase_of_mem hmem,
      card_pairsOfFour a₀_ne_b₀ a₀_ne_c₀ a₀_ne_d₀ b₀_ne_c₀ b₀_ne_d₀ c₀_ne_d₀]

/-- Every 4-point subset of `ℝ²` determines at most `5` unit distances. -/
theorem unitDistNum_le_five_of_card_eq_four {B : Finset ℝ²} (hB : B.card = 4) :
    unitDistNum B ≤ 5 := by
  classical
  rcases Finset.card_eq_four.mp hB with ⟨x₀, x₁, x₂, x₃, h01, h02, h03, h12, h13, h23, rfl⟩
  rw [unitDistNum, unitPairs_four_eq]
  let P6 := pairsOfFour x₀ x₁ x₂ x₃
  let F := {p ∈ P6 | dist p.out.1 p.out.2 = 1}
  change #F ≤ 5
  have hP6 : #P6 = 6 := card_pairsOfFour h01 h02 h03 h12 h13 h23
  have hle : #F ≤ 6 := by
    rw [← hP6]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  by_contra hgt
  have hEq : F = P6 := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  have hmem : ∀ u v : ℝ², u ∈ ({x₀, x₁, x₂, x₃} : Set ℝ²) →
      v ∈ ({x₀, x₁, x₂, x₃} : Set ℝ²) → u ≠ v → dist u v = 1 := by
    intro u v hu hv huv
    have hpF : s(u, v) ∈ F := by
      rw [hEq]
      exact mem_pairsOfFour_of_mem hu hv huv
    simpa [dist_sym2_out] using (Finset.mem_filter.mp hpF).2
  exact no_four_mutual_unit_distances
    (hmem x₀ x₁ (by simp) (by simp) h01)
    (hmem x₀ x₂ (by simp) (by simp) h02)
    (hmem x₀ x₃ (by simp) (by simp) h03)
    (hmem x₁ x₂ (by simp) (by simp) h12)
    (hmem x₁ x₃ (by simp) (by simp) h13)
    (hmem x₂ x₃ (by simp) (by simp) h23)

/-- The maximum number of unit distances among `4` points in `ℝ²` is `5`. -/
theorem maxUnitDistances_four : maxUnitDistances 4 = 5 :=
  maxUnitDistances_eq_of_witness_of_upper 4 5
    ⟨{a₀, b₀, c₀, d₀}, card_diamond, unitDistNum_diamond⟩
    (fun _ hB => unitDistNum_le_five_of_card_eq_four hB)

/-- Exact values for `n = 0, 1, 2, 3`. -/
theorem maxUnitDistances_zero : maxUnitDistances 0 = 0 :=
  maxUnitDistances_eq_of_witness_of_upper 0 0
    ⟨∅, Finset.card_empty, by simp [unitDistNum]⟩
    (fun B hB => by
      have h := unitDistNum_le_choose_two B
      rw [hB] at h
      simpa using h)

theorem maxUnitDistances_one : maxUnitDistances 1 = 0 :=
  maxUnitDistances_eq_of_witness_of_upper 1 0
    ⟨{b₀}, Finset.card_singleton b₀, by
      have h := unitDistNum_le_choose_two ({b₀} : Finset ℝ²)
      rw [Finset.card_singleton] at h
      simpa using h⟩
    (fun B hB => by
      have h := unitDistNum_le_choose_two B
      rw [hB] at h
      simpa using h)

theorem maxUnitDistances_two : maxUnitDistances 2 = 1 := by
  classical
  refine maxUnitDistances_eq_of_witness_of_upper 2 1
    ⟨{b₀, c₀}, Finset.card_pair b₀_ne_c₀, ?_⟩
    (fun B hB => by
      have h := unitDistNum_le_choose_two B
      rw [hB] at h
      simpa using h)
  have hle : unitDistNum ({b₀, c₀} : Finset ℝ²) ≤ 1 := by
    have h := unitDistNum_le_choose_two ({b₀, c₀} : Finset ℝ²)
    rw [Finset.card_pair b₀_ne_c₀] at h
    simpa using h
  have hpos : 0 < unitDistNum ({b₀, c₀} : Finset ℝ²) := by
    rw [unitDistNum, Finset.card_pos]
    refine ⟨s(b₀, c₀), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · rw [Finset.mem_sym2_iff]
      intro z hz
      rw [Sym2.mem_iff] at hz
      rcases hz with rfl | rfl <;> simp
    · rw [dist_sym2_out]; exact dist_b₀_c₀
  omega

theorem maxUnitDistances_three : maxUnitDistances 3 = 3 := by
  classical
  have hcard3 : ({a₀, b₀, c₀} : Finset ℝ²).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [a₀_ne_b₀, a₀_ne_c₀]),
        Finset.card_pair b₀_ne_c₀]
  refine maxUnitDistances_eq_of_witness_of_upper 3 3
    ⟨{a₀, b₀, c₀}, hcard3, ?_⟩
    (fun B hB => by
      have h := unitDistNum_le_choose_two B
      rw [hB] at h
      simpa using h)
  have hle : unitDistNum ({a₀, b₀, c₀} : Finset ℝ²) ≤ 3 := by
    have h := unitDistNum_le_choose_two ({a₀, b₀, c₀} : Finset ℝ²)
    rw [hcard3] at h
    simpa using h
  let S3 : Finset (Sym2 ℝ²) := {s(a₀, b₀), s(a₀, c₀), s(b₀, c₀)}
  have hS3_sub : S3 ⊆ {p ∈ ({a₀, b₀, c₀} : Finset ℝ²).sym2 | dist p.out.1 p.out.2 = 1} := by
    intro p hp
    dsimp [S3] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [Finset.mem_sym2_iff]
      intro z hz
      rcases hp with rfl | rfl | rfl <;>
        (rw [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> simp)
    · rcases hp with rfl | rfl | rfl <;> rw [dist_sym2_out]
      · exact dist_a₀_b₀
      · exact dist_a₀_c₀
      · exact dist_b₀_c₀
  have hS3_card : #S3 = 3 := card_pairsOfThree a₀_ne_b₀ a₀_ne_c₀ b₀_ne_c₀
  have hge : 3 ≤ unitDistNum ({a₀, b₀, c₀} : Finset ℝ²) := by
    rw [← hS3_card, unitDistNum]
    exact Finset.card_le_card hS3_sub
  omega

section PermHelpers

private lemma sym2_ne_missing {α : Type*} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    s(a, b) ≠ s(a, d) ∧ s(a, c) ≠ s(a, d) ∧ s(b, c) ≠ s(a, d) ∧
      s(b, d) ≠ s(a, d) ∧ s(c, d) ≠ s(a, d) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [ne_eq, Sym2.eq_iff]; tauto)

private lemma set4_perm_01 {α : Type*} (x₀ x₁ x₂ x₃ : α) :
    ({x₀, x₂, x₃, x₁} : Set α) = {x₀, x₁, x₂, x₃} := by
  ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma set4_perm_02 {α : Type*} (x₀ x₁ x₂ x₃ : α) :
    ({x₀, x₁, x₃, x₂} : Set α) = {x₀, x₁, x₂, x₃} := by
  ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma set4_perm_12 {α : Type*} (x₀ x₁ x₂ x₃ : α) :
    ({x₁, x₀, x₃, x₂} : Set α) = {x₀, x₁, x₂, x₃} := by
  ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma set4_perm_13 {α : Type*} (x₀ x₁ x₂ x₃ : α) :
    ({x₁, x₀, x₂, x₃} : Set α) = {x₀, x₁, x₂, x₃} := by
  ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma set4_perm_23 {α : Type*} (x₀ x₁ x₂ x₃ : α) :
    ({x₂, x₀, x₁, x₃} : Set α) = {x₀, x₁, x₂, x₃} := by
  ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma finset_coe_four {α : Type*} [DecidableEq α] (x₀ x₁ x₂ x₃ : α) :
    (({x₀, x₁, x₂, x₃} : Finset α) : Set α) = {x₀, x₁, x₂, x₃} := by
  simp

private lemma diamond_of_relabelled {a b c d : ℝ²}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hd : ∀ u v : ℝ², u ∈ ({a, b, c, d} : Set ℝ²) → v ∈ ({a, b, c, d} : Set ℝ²) →
      u ≠ v → s(u, v) ≠ s(a, d) → dist u v = 1) :
    ∃ f : ℝ² ≃ᵢ ℝ², f '' ({a₀, b₀, c₀, d₀} : Set ℝ²) = {a, b, c, d} := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := sym2_ne_missing hab hac hbd hcd
  exact exists_isometry_image_diamond had
    (hd a b (by simp) (by simp) hab n1)
    (hd a c (by simp) (by simp) hac n2)
    (hd b c (by simp) (by simp) hbc n3)
    (hd b d (by simp) (by simp) hbd n4)
    (hd c d (by simp) (by simp) hcd n5)

end PermHelpers

/-- Every 4-point subset `B ⊂ ℝ²` achieving `unitDistNum B = 5` is congruent to `{a₀, b₀, c₀, d₀}`
via a planar Euclidean isometry `f : ℝ² ≃ᵢ ℝ²`. -/
theorem exists_isometry_of_unitDistNum_eq_five {B : Finset ℝ²}
    (hB : B.card = 4) (hnum : unitDistNum B = 5) :
    ∃ f : ℝ² ≃ᵢ ℝ², f '' ({a₀, b₀, c₀, d₀} : Set ℝ²) = B := by
  classical
  rcases Finset.card_eq_four.mp hB with ⟨x₀, x₁, x₂, x₃, h01, h02, h03, h12, h13, h23, rfl⟩
  let P6 := pairsOfFour x₀ x₁ x₂ x₃
  let F := {p ∈ P6 | dist p.out.1 p.out.2 = 1}
  have hP6 : #P6 = 6 := card_pairsOfFour h01 h02 h03 h12 h13 h23
  have hF : #F = 5 := by
    rw [← hnum, unitDistNum, unitPairs_four_eq]
  have hsub : F ⊆ P6 := Finset.filter_subset _ _
  have hsdiff : #(P6 \ F) = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hP6, hF]
  rcases Finset.card_eq_one.mp hsdiff with ⟨q, hq_eq⟩
  have hq_mem : q ∈ P6 \ F := by rw [hq_eq]; exact Finset.mem_singleton_self q
  have hq_in_P6 : q ∈ P6 := (Finset.mem_sdiff.mp hq_mem).1
  have h_other : ∀ p ∈ P6, p ≠ q → dist p.out.1 p.out.2 = 1 := by
    intro p hp hne
    by_contra hnot
    have hp_sdiff : p ∈ P6 \ F :=
      Finset.mem_sdiff.mpr ⟨hp, fun hpF => hnot (Finset.mem_filter.mp hpF).2⟩
    rw [hq_eq, Finset.mem_singleton] at hp_sdiff
    exact hne hp_sdiff
  rw [finset_coe_four]
  have hd_base : ∀ u v : ℝ², u ∈ ({x₀, x₁, x₂, x₃} : Set ℝ²) →
      v ∈ ({x₀, x₁, x₂, x₃} : Set ℝ²) → u ≠ v → s(u, v) ≠ q → dist u v = 1 := by
    intro u v hu hv huv hne
    simpa [dist_sym2_out] using h_other (s(u, v)) (mem_pairsOfFour_of_mem hu hv huv) hne
  rcases mem_pairsOfFour_cases hq_in_P6 with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨f, hf⟩ := diamond_of_relabelled h02 h03 h01 h23 h12.symm h13.symm
      (fun u v hu hv => by rw [set4_perm_01] at hu hv; exact hd_base u v hu hv)
    exact ⟨f, hf.trans (set4_perm_01 x₀ x₁ x₂ x₃)⟩
  · obtain ⟨f, hf⟩ := diamond_of_relabelled h01 h03 h02 h13 h12 h23.symm
      (fun u v hu hv => by rw [set4_perm_02] at hu hv; exact hd_base u v hu hv)
    exact ⟨f, hf.trans (set4_perm_02 x₀ x₁ x₂ x₃)⟩
  · exact diamond_of_relabelled h01 h02 h03 h12 h13 h23 hd_base
  · obtain ⟨f, hf⟩ := diamond_of_relabelled h01.symm h13 h12 h03 h02 h23.symm
      (fun u v hu hv => by rw [set4_perm_12] at hu hv; exact hd_base u v hu hv)
    exact ⟨f, hf.trans (set4_perm_12 x₀ x₁ x₂ x₃)⟩
  · obtain ⟨f, hf⟩ := diamond_of_relabelled h01.symm h12 h13 h02 h03 h23
      (fun u v hu hv => by rw [set4_perm_13] at hu hv; exact hd_base u v hu hv)
    exact ⟨f, hf.trans (set4_perm_13 x₀ x₁ x₂ x₃)⟩
  · obtain ⟨f, hf⟩ := diamond_of_relabelled h02.symm h12.symm h23 h01 h03 h13
      (fun u v hu hv => by rw [set4_perm_23] at hu hv; exact hd_base u v hu hv)
    exact ⟨f, hf.trans (set4_perm_23 x₀ x₁ x₂ x₃)⟩

/--
**Erdős Problem #668 (`erdos_668.variants.four_points`)**:
For `n = 4` there is, up to planar congruence (`ℝ² ≃ᵢ ℝ²`), exactly one set of `4` points in `ℝ²`
which maximizes the number of unit distances: two unit equilateral triangles `abc` and `bcd` joined
by the shared edge `bc`.
-/
theorem erdos_668.variants.four_points :
    ∃ a b c d : ℝ², dist a b = 1 ∧ dist a c = 1 ∧ dist b c = 1 ∧ dist b d = 1 ∧ dist c d = 1 ∧
      ({a, b, c, d} : Finset ℝ²).card = 4 ∧
      ∀ B : Finset ℝ², B.card = 4 →
        (unitDistNum B = maxUnitDistances 4 ↔ ∃ f : ℝ² ≃ᵢ ℝ², f '' {a, b, c, d} = B) := by
  classical
  refine ⟨a₀, b₀, c₀, d₀, dist_a₀_b₀, dist_a₀_c₀, dist_b₀_c₀, dist_b₀_d₀, dist_c₀_d₀,
    card_diamond, ?_⟩
  intro B hB
  rw [maxUnitDistances_four]
  constructor
  · intro hnum
    exact exists_isometry_of_unitDistNum_eq_five hB hnum
  · rintro ⟨f, hf⟩
    let D : Finset ℝ² := {a₀, b₀, c₀, d₀}
    have hcoe : ((D.image f : Finset ℝ²) : Set ℝ²) = (B : Set ℝ²) := by
      rw [Finset.coe_image]
      simpa [D] using hf
    have hDB : D.image f = B := Finset.coe_inj.mp hcoe
    rw [← hDB, unitDistNum_image_isometryEquiv, unitDistNum_diamond]

/--
**Erdős Problem #668, Part (ii) (`erdos_668.parts.ii`)**:
It is NOT true that for every `n > 3` there exist at least two incongruent `n`-point subsets of
`ℝ²` maximizing the number of unit distances (`n = 4` has a unique extremal configuration up to
planar Euclidean isometry).
-/
theorem erdos_668.parts.ii :
    ¬ ∀ n : ℕ, 3 < n → ∃ A B : Finset ℝ², A.card = n ∧ B.card = n ∧
      unitDistNum A = maxUnitDistances n ∧ unitDistNum B = maxUnitDistances n ∧
      ¬ ∃ f : ℝ² ≃ᵢ ℝ², f '' A = B := by
  rcases erdos_668.variants.four_points with ⟨a, b, c, d, -, -, -, -, -, -, h⟩
  intro H
  obtain ⟨A, B, hA, hB, hAm, hBm, hAB⟩ := H 4 (by norm_num)
  obtain ⟨f, hf⟩ := (h A hA).1 hAm
  obtain ⟨g, hg⟩ := (h B hB).1 hBm
  exact hAB ⟨f.symm.trans g, by rw [← hf, ← hg, Set.image_image]; simp⟩

alias erdos_668_variants_four_points := erdos_668.variants.four_points
alias erdos_668_parts_ii := erdos_668.parts.ii

end Erdos668
