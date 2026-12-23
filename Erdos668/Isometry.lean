import Erdos668.Defs

/-!
# Planar Rigid Isometries and the Canonical Unit Diamond

Constructs the canonical 4-point unit diamond `{a₀, b₀, c₀, d₀} ⊂ ℝ²` consisting of two unit
equilateral triangles `a₀ b₀ c₀` and `b₀ c₀ d₀` sharing edge `b₀ c₀`, builds an explicit planar
rigid isometry `alignSegment b c hbc : ℝ² ≃ᵢ ℝ²` mapping `b₀ ↦ b` and `c₀ ↦ c` for any unit
segment `bc`, and classifies the intersection of two unit circles centered at `b₀` and `c₀`.
-/

open scoped EuclideanGeometry Finset

namespace Erdos668

lemma dist_sq_eq (p q : ℝ²) :
    dist p q ^ 2 = (p.ofLp 0 - q.ofLp 0) ^ 2 + (p.ofLp 1 - q.ofLp 1) ^ 2 := by
  rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

lemma dist_eq_one_iff (p q : ℝ²) :
    dist p q = 1 ↔ (p.ofLp 0 - q.ofLp 0) ^ 2 + (p.ofLp 1 - q.ofLp 1) ^ 2 = 1 := by
  constructor
  · intro h
    rw [← dist_sq_eq, h, one_pow]
  · intro h
    have hsq : dist p q ^ 2 = 1 ^ 2 := by rw [dist_sq_eq, h, one_pow]
    have hnn : 0 ≤ dist p q := dist_nonneg
    nlinarith [sq_nonneg (dist p q - 1)]

/-- Top apex `(0, √3 / 2)` of the canonical unit diamond. -/
noncomputable def a₀ : ℝ² := pt 0 (Real.sqrt 3 / 2)

/-- Left shared-edge vertex `(-1 / 2, 0)` of the canonical unit diamond. -/
noncomputable def b₀ : ℝ² := pt (-1 / 2) 0

/-- Right shared-edge vertex `(1 / 2, 0)` of the canonical unit diamond. -/
noncomputable def c₀ : ℝ² := pt (1 / 2) 0

/-- Bottom apex `(0, -√3 / 2)` of the canonical unit diamond. -/
noncomputable def d₀ : ℝ² := pt 0 (-(Real.sqrt 3 / 2))

lemma sqrt_three_pos : (0 : ℝ) < Real.sqrt 3 :=
  Real.sqrt_pos.mpr (by norm_num)

lemma sq_sqrt_three : Real.sqrt 3 ^ 2 = 3 :=
  Real.sq_sqrt (by norm_num)

lemma dist_a₀_b₀ : dist a₀ b₀ = 1 := by
  rw [dist_eq_one_iff]
  simp only [a₀, b₀, pt_ofLp_zero, pt_ofLp_one]
  nlinarith [sq_sqrt_three]

lemma dist_a₀_c₀ : dist a₀ c₀ = 1 := by
  rw [dist_eq_one_iff]
  simp only [a₀, c₀, pt_ofLp_zero, pt_ofLp_one]
  nlinarith [sq_sqrt_three]

lemma dist_b₀_c₀ : dist b₀ c₀ = 1 := by
  rw [dist_eq_one_iff]
  simp only [b₀, c₀, pt_ofLp_zero, pt_ofLp_one]
  norm_num

lemma dist_b₀_d₀ : dist b₀ d₀ = 1 := by
  rw [dist_eq_one_iff]
  simp only [b₀, d₀, pt_ofLp_zero, pt_ofLp_one]
  nlinarith [sq_sqrt_three]

lemma dist_c₀_d₀ : dist c₀ d₀ = 1 := by
  rw [dist_eq_one_iff]
  simp only [c₀, d₀, pt_ofLp_zero, pt_ofLp_one]
  nlinarith [sq_sqrt_three]

lemma dist_a₀_d₀_ne_one : dist a₀ d₀ ≠ 1 := by
  intro h
  have h1 := (dist_eq_one_iff a₀ d₀).mp h
  simp only [a₀, d₀, pt_ofLp_zero, pt_ofLp_one] at h1
  nlinarith [sq_sqrt_three]

lemma a₀_ne_b₀ : a₀ ≠ b₀ := by
  intro h
  have h0 : a₀.ofLp 0 = b₀.ofLp 0 := by rw [h]
  simp only [a₀, b₀, pt_ofLp_zero] at h0
  norm_num at h0

lemma a₀_ne_c₀ : a₀ ≠ c₀ := by
  intro h
  have h0 : a₀.ofLp 0 = c₀.ofLp 0 := by rw [h]
  simp only [a₀, c₀, pt_ofLp_zero] at h0
  norm_num at h0

lemma a₀_ne_d₀ : a₀ ≠ d₀ := by
  intro h
  have h1 : a₀.ofLp 1 = d₀.ofLp 1 := by rw [h]
  simp only [a₀, d₀, pt_ofLp_one] at h1
  linarith [sqrt_three_pos]

lemma b₀_ne_c₀ : b₀ ≠ c₀ := by
  intro h
  have h0 : b₀.ofLp 0 = c₀.ofLp 0 := by rw [h]
  simp only [b₀, c₀, pt_ofLp_zero] at h0
  norm_num at h0

lemma b₀_ne_d₀ : b₀ ≠ d₀ := by
  intro h
  have h0 : b₀.ofLp 0 = d₀.ofLp 0 := by rw [h]
  simp only [b₀, d₀, pt_ofLp_zero] at h0
  norm_num at h0

lemma c₀_ne_d₀ : c₀ ≠ d₀ := by
  intro h
  have h0 : c₀.ofLp 0 = d₀.ofLp 0 := by rw [h]
  simp only [c₀, d₀, pt_ofLp_zero] at h0
  norm_num at h0

lemma card_diamond : ({a₀, b₀, c₀, d₀} : Finset ℝ²).card = 4 := by
  classical
  have h1 : a₀ ∉ ({b₀, c₀, d₀} : Finset ℝ²) := by
    simp [a₀_ne_b₀, a₀_ne_c₀, a₀_ne_d₀]
  have h2 : b₀ ∉ ({c₀, d₀} : Finset ℝ²) := by
    simp [b₀_ne_c₀, b₀_ne_d₀]
  have h3 : c₀ ∉ ({d₀} : Finset ℝ²) := by
    simp [c₀_ne_d₀]
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_singleton]

/-- Every point in `ℝ²` at unit distance from both `b₀ = (-1/2, 0)` and `c₀ = (1/2, 0)` is either
`a₀ = (0, √3 / 2)` or `d₀ = (0, -√3 / 2)`. -/
lemma eq_a₀_or_d₀_of_dist_b₀_c₀ {q : ℝ²} (hb : dist q b₀ = 1) (hc : dist q c₀ = 1) :
    q = a₀ ∨ q = d₀ := by
  have hb' := (dist_eq_one_iff q b₀).mp hb
  have hc' := (dist_eq_one_iff q c₀).mp hc
  simp only [b₀, c₀, pt_ofLp_zero, pt_ofLp_one, sub_zero] at hb' hc'
  have hx : q.ofLp 0 = 0 := by nlinarith
  have hy_sq : (q.ofLp 1 - Real.sqrt 3 / 2) * (q.ofLp 1 + Real.sqrt 3 / 2) = 0 := by
    nlinarith [sq_sqrt_three]
  rcases mul_eq_zero.mp hy_sq with hy1 | hy2
  · left
    apply ext_pt
    · simpa [a₀] using hx
    · simp only [a₀, pt_ofLp_one]; linarith
  · right
    apply ext_pt
    · simpa [d₀] using hx
    · simp only [d₀, pt_ofLp_one]; linarith

/-- Explicit planar Euclidean rigid motion mapping `b₀ = (-1/2, 0) ↦ b` and `c₀ = (1/2, 0) ↦ c`
whenever `dist b c = 1`. -/
noncomputable def alignSegment (b c : ℝ²) (hbc : dist b c = 1) : ℝ² ≃ᵢ ℝ² := by
  let mx : ℝ := (b.ofLp 0 + c.ofLp 0) / 2
  let my : ℝ := (b.ofLp 1 + c.ofLp 1) / 2
  let ux : ℝ := c.ofLp 0 - b.ofLp 0
  let uy : ℝ := c.ofLp 1 - b.ofLp 1
  have hu : ux ^ 2 + uy ^ 2 = 1 := by
    have h1 := (dist_eq_one_iff c b).mp (by simpa [dist_comm] using hbc)
    simpa [ux, uy] using h1
  refine
    { toFun := fun p => pt (mx + p.ofLp 0 * ux - p.ofLp 1 * uy)
                           (my + p.ofLp 0 * uy + p.ofLp 1 * ux)
      invFun := fun q => pt ((q.ofLp 0 - mx) * ux + (q.ofLp 1 - my) * uy)
                            (-(q.ofLp 0 - mx) * uy + (q.ofLp 1 - my) * ux)
      left_inv := fun p => by
        apply ext_pt <;> simp
        · linear_combination p.ofLp 0 * hu
        · linear_combination p.ofLp 1 * hu
      right_inv := fun q => by
        apply ext_pt <;> simp
        · linear_combination (q.ofLp 0 - mx) * hu
        · linear_combination (q.ofLp 1 - my) * hu
      isometry_toFun := by
        rw [isometry_iff_dist_eq]
        intro x y
        have hsq : dist (pt (mx + x.ofLp 0 * ux - x.ofLp 1 * uy)
                            (my + x.ofLp 0 * uy + x.ofLp 1 * ux))
                        (pt (mx + y.ofLp 0 * ux - y.ofLp 1 * uy)
                            (my + y.ofLp 0 * uy + y.ofLp 1 * ux)) ^ 2 = dist x y ^ 2 := by
          rw [dist_sq_eq, dist_sq_eq]
          simp
          linear_combination ((x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2) * hu
        have h1 : 0 ≤ dist (pt (mx + x.ofLp 0 * ux - x.ofLp 1 * uy)
                               (my + x.ofLp 0 * uy + x.ofLp 1 * ux))
                           (pt (mx + y.ofLp 0 * ux - y.ofLp 1 * uy)
                               (my + y.ofLp 0 * uy + y.ofLp 1 * ux)) := dist_nonneg
        have h2 : 0 ≤ dist x y := dist_nonneg
        nlinarith }

lemma alignSegment_b₀ (b c : ℝ²) (hbc : dist b c = 1) :
    alignSegment b c hbc b₀ = b := by
  apply ext_pt <;> simp [alignSegment, b₀] <;> ring

lemma alignSegment_c₀ (b c : ℝ²) (hbc : dist b c = 1) :
    alignSegment b c hbc c₀ = c := by
  apply ext_pt <;> simp [alignSegment, c₀] <;> ring

/-- Any 4-point set `{a, b, c, d}` in `ℝ²` with `a ≠ d` and all 5 pairs `{a,b}, {a,c}, {b,c},
{b,d}, {c,d}` at unit distance is the image of `{a₀, b₀, c₀, d₀}` under `alignSegment b c`. -/
theorem exists_isometry_image_diamond {a b c d : ℝ²}
    (had : a ≠ d)
    (hab : dist a b = 1) (hac : dist a c = 1) (hbc : dist b c = 1)
    (hbd : dist b d = 1) (hcd : dist c d = 1) :
    ∃ f : ℝ² ≃ᵢ ℝ², f '' ({a₀, b₀, c₀, d₀} : Set ℝ²) = {a, b, c, d} := by
  let f := alignSegment b c hbc
  have hfb : f b₀ = b := alignSegment_b₀ b c hbc
  have hfc : f c₀ = c := alignSegment_c₀ b c hbc
  have hsb : f.symm b = b₀ := by rw [← hfb]; exact f.symm_apply_apply b₀
  have hsc : f.symm c = c₀ := by rw [← hfc]; exact f.symm_apply_apply c₀
  have ha_in : f.symm a = a₀ ∨ f.symm a = d₀ := by
    apply eq_a₀_or_d₀_of_dist_b₀_c₀
    · rw [← hsb, f.symm.dist_eq, hab]
    · rw [← hsc, f.symm.dist_eq, hac]
  have hd_in : f.symm d = a₀ ∨ f.symm d = d₀ := by
    apply eq_a₀_or_d₀_of_dist_b₀_c₀
    · rw [← hsb, f.symm.dist_eq, dist_comm, hbd]
    · rw [← hsc, f.symm.dist_eq, dist_comm, hcd]
  have hne : f.symm a ≠ f.symm d := fun h => had (f.symm.injective h)
  refine ⟨f, ?_⟩
  rcases ha_in with ha0 | had0 <;> rcases hd_in with hd0 | hdd0
  · exact (hne (ha0.trans hd0.symm)).elim
  · have hfa : f a₀ = a := by rw [← ha0]; exact f.apply_symm_apply a
    have hfd : f d₀ = d := by rw [← hdd0]; exact f.apply_symm_apply d
    ext z
    simp [hfa, hfb, hfc, hfd]
  · have hfd : f a₀ = d := by rw [← hd0]; exact f.apply_symm_apply d
    have hfa : f d₀ = a := by rw [← had0]; exact f.apply_symm_apply a
    ext z
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, rfl | rfl | rfl | rfl, rfl⟩
      · right; right; right; exact hfd
      · right; left; exact hfb
      · right; right; left; exact hfc
      · left; exact hfa
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨d₀, Or.inr (Or.inr (Or.inr rfl)), hfa⟩
      · exact ⟨b₀, Or.inr (Or.inl rfl), hfb⟩
      · exact ⟨c₀, Or.inr (Or.inr (Or.inl rfl)), hfc⟩
      · exact ⟨a₀, Or.inl rfl, hfd⟩
  · exact (hne (had0.trans hdd0.symm)).elim

/-- No 4 points in `ℝ²` can have all 6 pairwise distances equal to `1` (`K_4` is not a unit-distance
graph in the Euclidean plane). -/
theorem no_four_mutual_unit_distances {x₀ x₁ x₂ x₃ : ℝ²}
    (h01 : dist x₀ x₁ = 1) (h02 : dist x₀ x₂ = 1) (h03 : dist x₀ x₃ = 1)
    (h12 : dist x₁ x₂ = 1) (h13 : dist x₁ x₃ = 1) (h23 : dist x₂ x₃ = 1) :
    False := by
  let f := alignSegment x₁ x₂ h12
  have hfb : f b₀ = x₁ := alignSegment_b₀ x₁ x₂ h12
  have hfc : f c₀ = x₂ := alignSegment_c₀ x₁ x₂ h12
  have hsb : f.symm x₁ = b₀ := by rw [← hfb]; exact f.symm_apply_apply b₀
  have hsc : f.symm x₂ = c₀ := by rw [← hfc]; exact f.symm_apply_apply c₀
  have hx0 : f.symm x₀ = a₀ ∨ f.symm x₀ = d₀ := by
    apply eq_a₀_or_d₀_of_dist_b₀_c₀
    · rw [← hsb, f.symm.dist_eq, h01]
    · rw [← hsc, f.symm.dist_eq, h02]
  have hx3 : f.symm x₃ = a₀ ∨ f.symm x₃ = d₀ := by
    apply eq_a₀_or_d₀_of_dist_b₀_c₀
    · rw [← hsb, f.symm.dist_eq, dist_comm, h13]
    · rw [← hsc, f.symm.dist_eq, dist_comm, h23]
  have hd03 : dist (f.symm x₀) (f.symm x₃) = 1 := by
    rw [f.symm.dist_eq, h03]
  rcases hx0 with h0a | h0d <;> rcases hx3 with h3a | h3d
  · rw [h0a, h3a, dist_self] at hd03; norm_num at hd03
  · rw [h0a, h3d] at hd03; exact dist_a₀_d₀_ne_one hd03
  · rw [h0d, h3a, dist_comm] at hd03; exact dist_a₀_d₀_ne_one hd03
  · rw [h0d, h3d, dist_self] at hd03; norm_num at hd03

end Erdos668
