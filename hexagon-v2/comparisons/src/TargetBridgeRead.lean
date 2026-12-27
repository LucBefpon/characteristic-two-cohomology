import TargetBridgeLocalization
import TargetBridgeAffineMap

/-! Read a locally ringed map from any affine test whose image lies in
a chart. The inverse is the coordinate map constructed by localization. -/
namespace TargetBridge
open TopologicalSpace PrimeSpectrum LRS Char2Atlas
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K R S Y : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    [TopologicalSpace Y] {P : LRS K Y} {U : Opens Y}

def Spec.global (K S : Type) [Field K] [CommRing S] [Algebra K S] :
    S ≃ₐ[K] (Spec K S).obj ⊤ :=
  AlgEquiv.ofBijective (Spec.chart K S).coord (Fractions.globals K S)

theorem Spec.coord_ext (K : Type) [Field K] [Algebra K S] {s t : S}
    (h : ∀ p : PrimeSpectrum S, Chart.atCoord K p s = Chart.atCoord K p t) : s = t :=
  (Spec.global K S).injective (Subtype.ext (funext fun p => h p.val))

namespace Chart

variable (c : Chart P R U) (f : Hom (Spec K S) P) (m : ∀ p, f.pt p ∈ U)

def read : R →ₐ[K] S :=
  let i : ⊤ ≤ preimage f.cont U := fun p _ => m p
  (Spec.global K S).symm.toAlgHom.comp
    (((Spec K S).res i).comp ((f.pull U).comp c.coord))

theorem read_germ (p : PrimeSpectrum S) (r : R) :
    atCoord K p (c.read f m r) = f.map p (c.eval ⟨_,m p⟩ r) := by
  let i : ⊤ ≤ preimage f.cont U := fun p _ => m p
  have e : Spec.global K S (c.read f m r) =
      (Spec K S).res i (f.pull U (c.coord r)) := (Spec.global K S).apply_symm_apply _
  exact (congrArg ((Spec K S).germ (U := ⊤) (y := p) trivial) e).trans
    (((Spec K S).germ_res i (y := p) trivial _).trans (f.pull_germ p (m p) (c.coord r)))

theorem read_fromSpec (u : R →ₐ[K] S) : c.read (c.fromSpec u) (c.from_mem u) = u := by
  apply AlgHom.ext
  intro r
  apply Spec.coord_ext K
  exact fun p => (c.read_germ _ (c.from_mem u) p r).trans (c.from_coord u p r)

theorem fromSpec_read : c.fromSpec (c.read f m) = f := by
  apply c.hom_ext (c.from_mem _) m
  exact fun p r => (c.from_coord (c.read f m) p r).trans (c.read_germ f m p r)

theorem fromSpec_injective : Function.Injective (c.fromSpec (B := S)) := by
  intro u v e
  apply AlgHom.ext
  intro r
  apply Spec.coord_ext K
  intro p
  exact (c.from_coord u p r).symm.trans
    ((Hom.of_eq e p (c.from_mem u p) (c.from_mem v p) (c.coord r)).trans (c.from_coord v p r))

def tests (S : Type) [CommRing S] [Algebra K S] :
    (R →ₐ[K] S) ≃ {f : Hom (Spec K S) P // ∀ p, f.pt p ∈ U} where
  toFun u := ⟨c.fromSpec u,c.from_mem u⟩
  invFun f := c.read f.val f.property
  left_inv := c.read_fromSpec
  right_inv f := Subtype.ext (c.fromSpec_read f.val f.property)

end Chart

theorem Spec.map_bijective : Function.Bijective (Spec.map (K := K) (R := R) (B := S)) :=
  ⟨(Spec.chart K R).fromSpec_injective, fun f =>
    ⟨_, (Spec.chart K R).fromSpec_read f (fun _ => trivial)⟩⟩

#print axioms Spec.global
#print axioms Chart.read_germ
#print axioms Chart.tests
#print axioms Spec.map_bijective

end
end TargetBridge
