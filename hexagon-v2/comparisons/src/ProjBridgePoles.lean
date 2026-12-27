import ProjBridgeFrobenius
import Char2AtlasGlobal
import Char2AtlasSheafEquiv

/-! O(D) and stable splittings on the same supplied structure sheaf P.
The comparison is at a fixed Frobenius exponent in both directions. -/
noncomputable section
namespace ProjBridge
open TopologicalSpace Char2Atlas ModSheaf
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {K E Y ι : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {P : GivenSheaf K E Y} {T : ι → Subalgebra K E} [∀ i, IsFractionRing (T i) E]
    (a : P.Cover T) (I : ∀ y, Ideal (P.stalks y)) {U V : Opens Y}

def poleSheaf : ModSheaf P where
  obj := Tw I
  mod U := Module.compHom (Tw I U) (P.toSec U).toRingHom
  res := twRestrict
  id := twRestrict_id
  comp := twRestrict_comp
  scale {U V} i b s := by
    change twRestrict i (P.toSec U b • s) = P.toSec V (P.res i b) • twRestrict i s
    rw [P.natural, twRestrict_smul]
  glue := twist_sheaf

def distinguished : (poleSheaf I).obj ⊤ := inclusion I ⊤ 1

theorem distinguished_ne (y : Y) : distinguished I ≠ 0 := by
  intro h
  exact one_ne_zero (α := E) (congrArg (fun t : Tw I ⊤ => t.val ⟨y,trivial⟩) h)

include a in
theorem pole_invertible (he : EffectiveCartier I) : Invertible (poleSheaf I) := by
  intro y
  obtain ⟨U, hu, r, hr⟩ := he y
  let t := hr.trivialize.symm 1
  refine ⟨U, hu, t, ?_⟩
  intro V i
  let g := (hr.restrict_to i).trivialize
  have eq : (fun b : P.obj V => P.toSec V b • twRestrict i t) = g.symm ∘ a.equiv V := by
    funext b
    apply g.injective
    rw [Function.comp_apply, LinearEquiv.apply_symm_apply, map_smul]
    have ht : g (twRestrict i t) = 1 := by
      rw [show g (twRestrict i t) = restrict i (hr.trivialize t) from hr.trivialize_natural i t,
        show hr.trivialize t = 1 from hr.trivialize.apply_symm_apply _, map_one]
    rw [ht, smul_eq_mul, mul_one]
    rfl
  change Function.Bijective (fun b : P.obj V => P.toSec V b • twRestrict i t)
  rw [eq]
  exact g.symm.bijective.comp (a.equiv V).bijective

variable [CharP K 2] (e : ℕ)

theorem along_distinguished (b : P.obj U) :
    (along (distinguished I) e).app U b =
      inclusion I U ((a.equiv U b) ^ (2 ^ e)) := by
  change P.toSec U (b ^ (2 ^ e)) • inclusion I U 1 = inclusion I U _
  rw [map_pow, ← map_smul, smul_eq_mul, mul_one]
  rfl

def toSupplied (ρ : StableRetraction I e) : Hom (push (poleSheaf I) e) (regular P) where
  app U := show (push (poleSheaf I) e).obj U →ₗ[P.obj U] P.obj U from {
    toFun t := (a.equiv U).symm (ρ.app U t)
    map_add' s t := by
      change Tw I U at s t
      change (a.equiv U).symm (ρ.app U ((s : Tw I U) + (t : Tw I U))) = _
      rw [map_add, map_add]
    map_smul' b t := by
      change Tw I U at t
      change (a.equiv U).symm (ρ.app U (P.toSec U (b ^ (2 ^ e)) • (t : Tw I U))) =
        b * (a.equiv U).symm (ρ.app U t)
      rw [map_pow, ρ.linear, map_mul]
      exact congrArg (· * _) ((a.equiv U).symm_apply_apply b) }
  natural {U V} i s := by
    change Tw I U at s
    change (a.equiv V).symm (ρ.app V (twRestrict i s)) = P.res i ((a.equiv U).symm (ρ.app U s))
    rw [a.symm_natural, ρ.natural]

theorem toSupplied_split (ρ : StableRetraction I e) (b : P.obj U) :
    (toSupplied a I e ρ).app U ((along (distinguished I) e).app U b) = b := by
  rw [along_distinguished a]
  change (a.equiv U).symm (ρ.app U (inclusion I U ((a.equiv U b) ^ (2 ^ e)))) = b
  rw [ρ.split, AlgEquiv.symm_apply_apply]

def toAtlas (ρ : Hom (push (poleSheaf I) e) (regular P))
    (h : ∀ U (b : P.obj U), ρ.app U ((along (distinguished I) e).app U b) = b) :
    StableRetraction I e where
  app U := {
    toFun t := a.equiv U (ρ.app U t)
    map_zero' := (congrArg (a.equiv U) (map_zero (ρ.app U))).trans (map_zero _)
    map_add' s t := (congrArg (a.equiv U) (map_add (ρ.app U) s t)).trans (map_add _ _ _) }
  natural {U V} i s := by
    change restrict i (a.equiv U (ρ.app U s)) = a.equiv V (ρ.app V (twRestrict i s))
    exact (a.natural i (ρ.app U s)).symm.trans (congrArg (a.equiv V) (ρ.natural i s).symm)
  linear U b t := by
    obtain ⟨f,rfl⟩ := (a.equiv U).surjective b
    change a.equiv U (ρ.app U ((a.equiv U f) ^ (2 ^ e) • t)) = a.equiv U f * a.equiv U (ρ.app U t)
    rw [← map_pow]
    exact (congrArg (a.equiv U) ((ρ.app U).map_smul f t)).trans (map_mul (a.equiv U) f (ρ.app U t))
  split U b := by
    obtain ⟨f,rfl⟩ := (a.equiv U).surjective b
    change a.equiv U (ρ.app U (inclusion I U ((a.equiv U f) ^ (2 ^ e)))) = a.equiv U f
    exact congrArg (a.equiv U) (by rw [← along_distinguished a]; exact h U f)

include a in
theorem retraction_iff :
    Nonempty (StableRetraction I e) ↔
      ∃ ρ : Hom (push (poleSheaf I) e) (regular P),
        ∀ U (b : P.obj U), ρ.app U ((along (distinguished I) e).app U b) = b :=
  ⟨fun ⟨ρ⟩ => ⟨toSupplied a I e ρ, fun _ => toSupplied_split a I e ρ⟩,
    fun ⟨ρ,h⟩ => ⟨toAtlas a I e ρ h⟩⟩

end ProjBridge
end
