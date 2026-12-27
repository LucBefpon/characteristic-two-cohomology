import TargetBridgeRectangleOpen
import TargetBridgeProbe
import TargetBridgeNeighborhood

/-! The tensor rectangle is an open immersion when the ambient product
is locally affine. Only the injectivity of the stalk map uses a local
chart on the product, and no reducedness of that chart is needed. -/
namespace TargetBridge
open TopologicalSpace PrimeSpectrum LRS Algebra.TensorProduct
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 860000

variable {K R B S Y Z D : Type} [Field K] [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace D]
    {P : LRS K Y} {Q : LRS K Z} {M : LRS K D} {U : Opens Y} {V : Opens Z}

theorem LRS.Hom.injective_of_comp {f : Hom Q P} {l : Hom M Q} {u : Hom M P}
    (e : f.comp l = u) (x : D) (hu : Function.Injective (u.map x)) :
    Function.Injective (f.map (l.pt x)) := by
  subst u
  exact fun _ _ h => hu (congrArg (l.map x) h)

namespace Binary
variable (b : Binary P Q M) (c : Chart P R U) (d : Chart Q B V)

theorem rectangle_surj (q : PrimeSpectrum (R ⊗[K] B)) :
    Function.Surjective ((b.rectangle c d).map q) := by
  let f := (b.rectangle c d).map q
  let e := (M.germ (b.landing c d q)).comp (b.coords c d)
  let v : R ⊗[K] B →ₐ[K] (Spec K (R ⊗[K] B)).stalk q := Chart.atCoord K q
  have hv (r) : f (e r) = v r := b.coords_pull c d q r
  intro t
  obtain ⟨a,s,hs,h⟩ := (Spec.chart K (R ⊗[K] B)).present ⟨q,trivial⟩ t
  have un : IsUnit (e s) := (b.coords_unit c d q s).mpr hs
  obtain ⟨w,hw⟩ := un.exists_left_inv
  refine ⟨e a * w,(un.map f).mul_right_cancel ?_⟩
  exact ((map_mul f _ _).symm.trans
    (congrArg f ((mul_assoc _ _ _).trans ((congrArg (e a * ·) hw).trans (mul_one _))))).trans
      ((hv a).trans ((congrArg (t * ·) (hv s)).trans h).symm)

theorem rectangle_inj (q : PrimeSpectrum (R ⊗[K] B)) {W : Opens D}
    (l : Chart M S W) (m : (b.rectangle c d).pt q ∈ W) :
    Function.Injective ((b.rectangle c d).map q) := by
  let x : W := ⟨(b.rectangle c d).pt q,m⟩
  let r := IsLocalRing.closedPoint (M.stalk x.val)
  let f := l.probe x
  have h : f.pt r = (b.rectangle c d).pt q := l.probe_point x
  have hr : f.pt r ∈ b.dom (U := U) (V := V) := h.symm ▸ b.landing c d q
  obtain ⟨k,e,_⟩ := (b.rectangle_tests c d f).mp fun t =>
    ((IsLocalRing.specializes_closedPoint t).map f.cont).mem_open
      (b.dom (U := U) (V := V)).isOpen hr
  have hk : k.pt r = q := b.rectangle_injective c d ((congrArg (fun u => Hom.pt u r) e).trans h)
  exact hk ▸ Hom.injective_of_comp e r (l.probe_injective x)

theorem rectangle_immersion (hm : ∀ z ∈ b.dom (U := U) (V := V),
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra K C) (W : Opens D),
      z ∈ W ∧ Nonempty (Chart M C W)) : (b.rectangle c d).IsOpenImmersion := by
  refine ⟨b.rectangle_emb c d,fun q => ⟨?_,b.rectangle_surj c d q⟩⟩
  obtain ⟨C,_,_,W,m,⟨l⟩⟩ := hm _ (b.landing c d q)
  exact b.rectangle_inj c d q l m

theorem rectangle_of_affines (hm : AffineOpens M) : (b.rectangle c d).IsOpenImmersion :=
  b.rectangle_immersion c d fun z _ =>
    let n := hm.locally.nb z
    ⟨n.B,n.ring,n.alg,n.dom,n.mem,⟨n.chart⟩⟩

#print axioms rectangle_surj
#print axioms rectangle_inj
#print axioms rectangle_immersion
#print axioms rectangle_of_affines

end Binary
end
end TargetBridge
