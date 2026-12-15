import OMAReductions.R_mo_429674_R1
import Mathlib.Analysis.InnerProductSpace.Adjoint

open MeasureTheory Set Metric Matrix
open scoped Pointwise ENNReal
open OMA.S_mo_429674 (Unitary coordinateVolume sphereProbability)
namespace Angular
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev E (ι : Type) [Fintype ι] := EuclideanSpace ℂ ι
abbrev S (ι : Type) [Fintype ι] := sphere (0 : E ι) 1

instance haar : (coordinateVolume ι).IsAddHaarMeasure := by
  exact (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => ℂ)).symm.isAddHaarMeasure_map volume

def rot (U : Unitary ι) : E ι ≃ₗᵢ[ℂ] E ι where
  toLinearMap := U.val.toEuclideanLin
  invFun := U.val.conjTranspose.toEuclideanLin
  left_inv x := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, mulVec_mulVec, ← Matrix.star_eq_conjTranspose, U.property.1]
  right_inv x := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, mulVec_mulVec, ← Matrix.star_eq_conjTranspose, U.property.2]
  norm_map' := by
    apply (LinearMap.norm_map_iff_inner_map_map U.val.toEuclideanLin).mpr
    intro x y
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, mulVec_mulVec, ← Matrix.star_eq_conjTranspose, U.property.1]

def act (U : Unitary ι) (x : S ι) : S ι :=
  ⟨rot U x.val, by simp⟩

theorem preserve (U : Unitary ι) :
    MeasurePreserving (act U) (sphereProbability ι) (sphereProbability ι) := by
  let L : E ι ≃ₗᵢ[ℝ] E ι := { (rot U).toLinearEquiv.restrictScalars ℝ with norm_map' := (rot U).norm_map }
  have hp : MeasurePreserving L (coordinateVolume ι) (coordinateVolume ι) := by
    rw [Measure.isAddLeftInvariant_eq_smul (coordinateVolume ι) (volume : Measure (E ι))]
    exact L.measurePreserving.smul_measure _
  have hm : Measurable (act U) :=
    (L.continuous.measurable.comp measurable_subtype_coe).subtype_mk
  suffices MeasurePreserving (act U) (coordinateVolume ι).toSphere (coordinateVolume ι).toSphere from
    this.smul_measure _
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.toSphere_apply' _ (hm hs), Measure.toSphere_apply' _ hs,
    ← hp.measure_preimage_emb L.toHomeomorph.measurableEmbedding (Ioo (0 : ℝ) 1 • (Subtype.val '' s))]
  congr 2
  ext z
  constructor
  · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
    change L (r • x.val) ∈ Ioo (0 : ℝ) 1 • (Subtype.val '' s)
    rw [map_smul]
    exact ⟨r, hr, _, ⟨act U x, hx, rfl⟩, rfl⟩
  · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, he⟩
    let x : S ι := ⟨L.symm y.val, by simp⟩
    have hxy : act U x = y := Subtype.ext (L.apply_symm_apply y.val)
    refine ⟨r, hr, _, ⟨x, show act U x ∈ s from hxy.symm ▸ hy, rfl⟩, ?_⟩
    apply L.injective
    rw [map_smul, show L x.val = y.val from L.apply_symm_apply _]
    exact he

def axis (j : ι) : S ι :=
  ⟨EuclideanSpace.single j 1, by simp⟩

theorem col (U : Unitary ι) (j i : ι) :
    (act U (axis j)).val i = U i j := by
  change (U.val *ᵥ Pi.single j (1 : ℂ)) i = _
  rw [mulVec_single_one]
  rfl

theorem orbit (x : S ι) (j : ι) : ∃ g : Unitary ι, act g (axis j) = x := by
  let v : ι → E ι := fun _ => x.val
  have ho : Orthonormal ℂ (({j} : Set ι).domRestrict v) := by
    refine ⟨fun _ => mem_sphere_zero_iff_norm.mp x.property, ?_⟩
    intro a b hab
    exact (hab (Subsingleton.elim _ _)).elim
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp [E])
  let a := EuclideanSpace.basisFun ι ℂ
  refine ⟨⟨_, a.toMatrix_orthonormalBasis_mem_unitary b⟩, Subtype.ext ?_⟩
  ext i
  rw [col]
  change a.toBasis.repr (b j) i = _
  rw [hb j (by simp), OrthonormalBasis.coe_toBasis_repr_apply]
  rfl

theorem joint : Measurable (fun p : Unitary ι × S ι => act p.1 p.2) := by
  apply Measurable.subtype_mk
  apply (MeasurableEquiv.toLp 2 (ι → ℂ)).measurable.comp
  apply measurable_pi_lambda
  intro i
  change Measurable (fun p : Unitary ι × S ι => ∑ j, p.1 i j * p.2.val j)
  apply Finset.measurable_fun_sum
  intro j _
  have M : Measurable (fun U : Unitary ι => U.val) :=
    Measurable.of_comap_le le_rfl
  exact (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp M)).comp measurable_fst).mul
    (((PiLp.continuous_apply 2 (fun _ : ι => ℂ) j).measurable.comp measurable_subtype_coe).comp measurable_snd)
end
end Angular

open Angular
theorem OMA.solution : OMA.R_mo_429674_R1.H1 := by
  intro m n
  let ι := OMA.S_mo_429674.Index m n
  refine ⟨?_, axis (0, 0), act, joint, preserve, ?_, ?_⟩
  · let μ := (coordinateVolume ι).toSphere
    have hn : μ univ ≠ 0 := mt Measure.measure_univ_eq_zero.mp (Measure.toSphere_ne_zero _)
    constructor
    exact ENNReal.inv_mul_cancel hn (measure_ne_top μ univ)
  · intro x
    obtain ⟨g, hg⟩ := orbit x (0, 0)
    refine ⟨g, fun U => ?_⟩
    rw [← hg]
    apply Subtype.ext
    change WithLp.toLp 2 (U.val *ᵥ (g.val *ᵥ _)) = WithLp.toLp 2 ((U.val * g.val) *ᵥ _)
    rw [mulVec_mulVec]
  · intro U
    ext i j
    exact col U (0, 0) (i, j)
