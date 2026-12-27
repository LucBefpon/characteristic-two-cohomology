import ProjBridgeCoordinates

/-!
The ordinary direct sum of global sections, with a product induced by
tensor multiplication on the given sheaf. No ring structure is transported
from a rational-function model.
-/
noncomputable section
namespace ProjBridge
open Char2Atlas TopologicalSpace
open scoped DirectSum
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K E Y ι : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {P : GivenSheaf K E Y} (D : LineBundleCover P.stalks ι)

abbrev Global (n : ℕ) := Power D n ⊤

theorem global_ext {x y : GradedMonoid (Global D)} (h : x.fst = y.fst)
    (e : ∀ i z, (x.snd.val i).val z = (y.snd.val i).val z) : x = y := by
  obtain ⟨n, x⟩ := x
  obtain ⟨m, y⟩ := y
  change n = m at h
  subst m
  exact congrArg (GradedMonoid.mk n) (Power.ext e)

instance globalRing : DirectSum.GCommRing (Global D) where
  mul := Power.mul
  one := Power.unit D ⊤
  mul_zero := fun _ => Power.ext fun _ _ => mul_zero _
  zero_mul := fun _ => Power.ext fun _ _ => zero_mul _
  add_mul := fun _ _ _ => Power.ext fun _ _ => add_mul _ _ _
  mul_add := fun _ _ _ => Power.ext fun _ _ => mul_add _ _ _
  one_mul := fun x => global_ext D (zero_add x.fst) fun _ _ => one_mul _
  mul_one := fun x => global_ext D (add_zero x.fst) fun _ _ => mul_one _
  mul_comm := fun x y => global_ext D (add_comm x.fst y.fst) fun _ _ => mul_comm _ _
  mul_assoc := fun x y z => global_ext D (add_assoc x.fst y.fst z.fst) fun _ _ => mul_assoc _ _ _
  gnpow_zero' := @GradedMonoid.GMonoid.gnpowRec_zero ℕ (Global D) _ ⟨Power.mul⟩ ⟨Power.unit D ⊤⟩
  gnpow_succ' := @GradedMonoid.GMonoid.gnpowRec_succ ℕ (Global D) _ ⟨Power.mul⟩ ⟨Power.unit D ⊤⟩
  natCast n := n • Power.unit D ⊤
  natCast_zero := zero_smul ℕ _
  natCast_succ n := by rw [add_smul, one_smul]
  intCast n := n • Power.unit D ⊤
  intCast_ofNat n := natCast_zsmul (Power.unit D ⊤) n
  intCast_negSucc_ofNat n := negSucc_zsmul (Power.unit D ⊤) n

instance globalSemiring : DirectSum.GCommSemiring (Global D) :=
  (globalRing D).toGCommSemiring

instance globalAlgebra : DirectSum.GAlgebra K (Global D) where
  toFun := { toFun := fun k => k • Power.unit D ⊤
             map_zero' := zero_smul _ _
             map_add' := fun _ _ => add_smul _ _ _ }
  map_one := one_smul K (Power.unit D ⊤)
  map_mul := by
    intro k l
    apply global_ext D (zero_add 0).symm
    intro i x
    change (k*l) • (1 : E) = (k • (1 : E)) * (l • (1 : E))
    rw [mul_smul, smul_mul_assoc, one_mul]
  commutes := fun _ _ => GradedMonoid.GCommMonoid.mul_comm _ _
  smul_def := by
    intro k x
    apply global_ext D (zero_add x.fst).symm
    intro i y
    change k • (x.snd.val i).val y = (k • (1 : E)) * (x.snd.val i).val y
    rw [smul_mul_assoc, one_mul]

abbrev SectionAlgebra := ⨁ n : ℕ, Global D n

instance sectionCommRing : CommRing (SectionAlgebra D) := DirectSum.commRing (Global D)

def entry (n : ℕ) : Global D n →ₗ[K] SectionAlgebra D :=
  DirectSum.lof K ℕ (Global D) n

theorem entry_mul {n m : ℕ} (s : Global D n) (t : Global D m) :
    entry D n s * entry D m t = entry D (n+m) (Power.mul s t) :=
  DirectSum.of_mul_of s t

theorem entry_unit : entry D 0 (Power.unit D ⊤) = 1 := rfl

end ProjBridge
end
