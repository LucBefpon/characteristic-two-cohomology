import CharTwo.VertexDualityRestriction

/-!
# The quotient ring action on ordinary Ext

The action is induced by actual multiplication in the source of Hom.
A top class on the free cover gives a free generator for this action.
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
set_option autoImplicit false
variable {K P T ι : Type} [Field K] [CommRing P] [Algebra K P] [CommRing T] [Algebra P T]
    {q : ι → T} {S : Finset ι} {i : ι} {n : ℕ}
    {R : Type} [CommRing R] [Algebra P R] {π : T →ₐ[P] R}

abbrev cls (K P R : Type) [Field K] [CommRing P] [Algebra K P] [CommRing R]
    [Algebra P R] (n : ℕ) : extCycles K P R n →ₗ[P] Ext K P R n :=
  (extBoundaries K P R n).mkQ

def multZ (a : R) : Module.End P (extCycles K P R n) where
  toFun x := ⟨act a x.val,(mem_extCycles _).mpr fun b => (mem_extCycles _).mp x.property (a*b)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def mult (a : R) : Module.End P (Ext K P R n) :=
  (extBoundaries K P R n).liftQ ((cls K P R n).comp (multZ a)) (fun x hx =>
    (Submodule.Quotient.mk_eq_zero _).mpr ((mem_boundary _).mpr (((mem_boundary x).mp hx).acted a)))

theorem mult_cls (a : R) (x : extCycles K P R n) :
    mult a (cls K P R n x) = cls K P R n (multZ a x) := rfl

def generate (z : extCycles K P R n) : R →ₗ[P] Ext K P R n where
  toFun a := cls K P R n (multZ a z)
  map_add' a b := by
    rw [←map_add]
    exact congrArg (cls K P R n) (Subtype.ext (act_add a b z.val))
  map_smul' c a := by
    rw [RingHom.id_apply,←map_smul]
    apply congrArg (cls K P R n)
    exact Subtype.ext (LinearMap.ext fun t => by
      change z.val ((c • a)*t) = c • z.val (a*t)
      rw [smul_mul_assoc,map_smul])

theorem generate_one (z : extCycles K P R n) : generate z 1 = cls K P R n z :=
  congrArg (cls K P R n) (Subtype.ext (act_one _))

theorem generate_mul (z : extCycles K P R n) (a b : R) :
    generate z (a*b) = mult a (generate z b) :=
  congrArg (cls K P R n) (Subtype.ext (act_mul a b z.val).symm)

namespace QuotientBy
variable (H : QuotientBy q S π) {z : extCycles K P R n}
    (M : Top q S (z.val.comp π.toLinearMap))
include H M

theorem bijective : Function.Bijective (generate z) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨t,rfl⟩ := H.onto a
    have h := (H.boundary (multZ (π t) z)).mpr ((Submodule.Quotient.mk_eq_zero _).mp ha)
    change Boundary q S ((act (π t) z.val).comp π.toLinearMap) at h
    rw [act_pull] at h
    exact (H.kernel t).mpr ((M.kernel t).mp h)
  intro x
  obtain ⟨y,rfl⟩ := (extBoundaries K P R n).mkQ_surjective x
  obtain ⟨t,ht⟩ := M.onto _ (H.closed y)
  refine ⟨π t,Eq.symm (sub_eq_zero.mp ?_)⟩
  change cls K P R n y - cls K P R n (multZ (π t) z) = 0
  rw [←map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  apply (H.boundary _).mp
  change Boundary q S (y.val.comp π.toLinearMap - (act (π t) z.val).comp π.toLinearMap)
  rw [act_pull]
  exact ht

theorem vanishing {k : ℕ} (hk : k ≠ n) : Subsingleton (Ext K P R k) := by
  have h (x : Ext K P R k) : x = 0 := by
    obtain ⟨y,rfl⟩ := (extBoundaries K P R k).mkQ_surjective x
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ((H.boundary y).mp (M.other k hk _ (H.closed y)))
  exact ⟨fun x y => (h x).trans (h y).symm⟩

end QuotientBy
end
end CharTwo.Canonical.Ambient
