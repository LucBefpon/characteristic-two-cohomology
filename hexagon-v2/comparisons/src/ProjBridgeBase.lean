import ProjBridgeIntrinsic

/-! The scalar action on the independently constructed direct sum comes
from the given structure sheaf. Its degree-zero algebra is the ring of
global functions, and its degree-one vector space is the section space
of the original sheaf. -/
noncomputable section
namespace ProjBridge
open TopologicalSpace Char2Atlas ModSheaf
set_option autoImplicit false
set_option maxHeartbeats 560000

variable {K E Y ι κ : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {P : GivenSheaf K E Y} (D : LineBundleCover P.stalks ι)
    {T : κ → Subalgebra K E} [∀ i, IsFractionRing (T i) E] (a : P.Cover T)
    {n : ℕ} {U : Opens Y}

theorem Power.base_smul (k : K) (s : Power D n U) :
    algebraMap K (P.obj U) k • s = k • s := by
  apply Power.ext
  intro i x
  rw [Power.scale_val, AlgHom.commutes]
  exact (Algebra.smul_def k ((s.val i).val x)).symm

theorem scalar_product (b : P.obj ⊤) (s : Global D n) :
    entry D 0 (Power.scalars D ⊤ b) * entry D n s = entry D n (b • s) := by
  rw [mul_comm,entry_mul]
  apply congrArg (entry D n)
  apply Power.ext
  intro i x
  change (s.val i).val x * ((Power.scalars D ⊤ b).val i).val x = _
  rw [Power.scalars_val,Power.scale_val,mul_comm]

def baseMap : P.obj ⊤ →ₐ[K] SectionAlgebra D where
  toFun b := entry D 0 (Power.scalars D ⊤ b)
  map_zero' := by rw [map_zero,map_zero]
  map_one' := by
    change entry D 0 ((1 : P.obj ⊤) • Power.unit D ⊤) = 1
    rw [one_smul,entry_unit]
  map_add' b c := by rw [map_add,map_add]
  map_mul' b c := by
    rw [scalar_product]
    exact congrArg (entry D 0) (mul_smul b c (Power.unit D ⊤))
  commutes' k := by
    change entry D 0 (algebraMap K (P.obj ⊤) k • Power.unit D ⊤) = _
    rw [Power.base_smul,map_smul,entry_unit,Algebra.smul_def,mul_one]

include a in
theorem base_injective : Function.Injective (baseMap D) := by
  intro b c he
  apply (Power.scalars_bijective a D ⊤).injective
  exact DirectSum.of_injective (β := Global D) 0 he

include a in
theorem base_image : Set.range (baseMap D) = Set.range (entry D 0) := by
  apply Set.ext
  intro s
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨Power.scalars D ⊤ b,rfl⟩
  · rintro ⟨t,rfl⟩
    obtain ⟨b,rfl⟩ := (Power.scalars_bijective a D ⊤).surjective t
    exact ⟨b,rfl⟩

/-- Degree one, with K acting via the very algebra structure on P. -/
def ModSheaf.firstDegree (L : ModSheaf P) (hl : Invertible L) :
    letI := Module.compHom (L.obj ⊤) (algebraMap K (P.obj ⊤))
    L.obj ⊤ ≃ₗ[K] L.sections hl 1 := by
  letI := Module.compHom (L.obj ⊤) (algebraMap K (P.obj ⊤))
  let e := ((L.frames hl).iso a).app ⊤
  exact { e.toAddEquiv with
    map_smul' := fun k s =>
      (e.map_smul (algebraMap K (P.obj ⊤) k) s).trans (Power.base_smul _ k (e s)) }

end ProjBridge
end
