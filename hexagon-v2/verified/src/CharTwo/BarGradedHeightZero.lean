import CharTwo.BarGradedHeight
import CharTwo.VertexCartanHeight

/-!
# The degree-zero summand of the height direct sum

The map from the ground field is explicitly the class of a scalar times one.
-/

noncomputable section

namespace CharTwo.AffineGroup.Flag.Data

variable {K A B : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {X : G.AlgebraAction B} [IsDomain d.Cartan]

theorem sectionPiece_constants (hex : d.Expansion) (hf : Module.Finite K (d.nabla 0)) :
    d.sectionPiece d.height 0 = LinearMap.range (Algebra.linearMap K d.SectionSum) := by
  apply Submodule.ext
  intro z
  constructor
  · intro h
    obtain ⟨c,hc⟩ := hex.height_connected hf (d.sectionEquiv z) h
    refine ⟨c,d.sectionEquiv.injective ?_⟩
    exact (d.sectionEquiv.commutes c).trans hc
  · rintro ⟨c,rfl⟩
    change d.sectionEquiv (algebraMap K d.SectionSum c) ∈ d.cartanPiece d.height 0
    rw [AlgEquiv.commutes]
    exact d.cartanHeightGrading.scalar c

namespace HeightIso

variable (e : d.HeightIso X) (hex : d.Expansion) (hf : Module.Finite K (d.nabla 0))

include e hex hf in
theorem heightSummand_zero :
    (d.heightFiltration X).stepSummand 0 =
      LinearMap.range (Algebra.linearMap K (d.HeightSum X)) := by
  apply Submodule.ext
  intro z
  rw [← e.direct_height,sectionPiece_constants hex hf]
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c,e.direct.injective ((e.direct.commutes c).trans hc)⟩
  · rintro ⟨c,rfl⟩
    exact ⟨c,(e.direct.commutes c).symm⟩

include e hex hf in
theorem W_zero_iff (x : B) : x ∈ d.W X.rep 0 ↔ ∃ c : K, algebraMap K B c = x := by
  constructor
  · intro hx
    let J := d.heightFiltration X
    let z : J.space 0 := ⟨x,hx⟩
    have hz := J.stepTerm_mem 0 z
    rw [show J.stepSummand 0 = _ from e.heightSummand_zero hex hf] at hz
    obtain ⟨c,hc⟩ := hz
    change algebraMap K J.StepSum c = J.stepTerm 0 z at hc
    rw [Algebra.algebraMap_eq_smul_one, ← J.stepTerm_one, ← map_smul, J.stepTerm_eq_iff] at hc
    have hneg : J.space (0-1) = ⊥ := e.W_negative (by decide)
    rw [hneg,Submodule.mem_bot,sub_eq_zero] at hc
    exact ⟨c,(Algebra.algebraMap_eq_smul_one c).trans hc⟩
  · rintro ⟨c,rfl⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact (d.W X.rep 0).smul_mem c (d.W_one X)

include e hex hf in
theorem zeroClass_bijective :
    Function.Bijective (LinearMap.toSpanSingleton K _
      ((d.heightFiltration X).stepClass 0 ⟨1,d.W_one X⟩)) := by
  let J := d.heightFiltration X
  have hs (c : K) :
      DirectSum.lof K ℤ J.stepQuotient 0 (c • J.stepClass 0 ⟨1,J.one⟩) =
        algebraMap K J.StepSum c := by
    rw [map_smul, Algebra.algebraMap_eq_smul_one, ← J.stepTerm_one]
    rfl
  constructor
  · intro c a h
    have he := congrArg (DirectSum.lof K ℤ J.stepQuotient 0) h
    have he' : algebraMap K J.StepSum c = algebraMap K J.StepSum a :=
      (hs c).symm.trans (he.trans (hs a))
    let f := e.direct.trans d.sectionEquiv
    exact (algebraMap K d.Cartan).injective
      ((f.commutes c).symm.trans ((congrArg f he').trans (f.commutes a)))
  · intro x
    obtain ⟨x,rfl⟩ := J.stepClass_surjective 0 x
    obtain ⟨c,hc⟩ := (e.W_zero_iff hex hf x.val).mp x.property
    refine ⟨c,?_⟩
    change c • J.stepClass 0 ⟨1,J.one⟩ = J.stepClass 0 x
    rw [← map_smul]
    exact congrArg (J.stepClass 0) (Subtype.ext ((Algebra.algebraMap_eq_smul_one c).symm.trans hc))

def zeroClassEquiv : K ≃ₗ[K] (d.heightFiltration X).stepQuotient 0 :=
  LinearEquiv.ofBijective _ (e.zeroClass_bijective hex hf)

theorem zeroClassEquiv_apply (c : K) :
    e.zeroClassEquiv hex hf c = c • (d.heightFiltration X).stepClass 0 ⟨1,d.W_one X⟩ := rfl

end HeightIso
end CharTwo.AffineGroup.Flag.Data
