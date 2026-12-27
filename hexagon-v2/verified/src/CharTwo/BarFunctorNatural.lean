import CharTwo.BarFunctorChange

/-!
# Pullback along group maps in independent coordinates

The upper arrow can be any map between the chosen presentations
that represents the extension of the original group morphism.
-/

namespace CharTwo.BarFunctor
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open AffineGroup Symbol

variable {K A D : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} (L : Type) [Field L] [Algebra K L]
    [CommRing D] [Algebra L D] {X : AffineGroup L D}
    (i : X.Isomorphism (G.extendField L))

variable {B E : Type} [CommRing B] [Algebra K B] {J : AffineGroup K B}
    [CommRing E] [Algebra L E] {Y : AffineGroup L E}
    (j : Y.Isomorphism (J.extendField L)) (f : G.Hom J) (g : X.Hom Y)
    [CharP K 2] [CharP L 2] [Algebra.FiniteType K A] [Algebra.FiniteType L D]
    [Algebra.FiniteType K B] [Algebra.FiniteType L E]
    (h : G.Reductive) (k : J.Reductive) (u : X.Reductive) (v : Y.Reductive)

structure ChartNaturality : Prop where
  ext : ∀ x, g.pullExt (ext L j x) = ext L i
    (Algebra.TensorProduct.map (AlgHom.id L L) f.pullExt x)
  tate : ∀ x, g.pullT (tate L j x) = tate L i
    (Algebra.TensorProduct.map (AlgHom.id L L) f.pullT x)
  graded : ∀ x, g.pullGrT (graded L j x) = graded L i
    (Algebra.TensorProduct.map (AlgHom.id L L) f.pullGrT x)
  cone : ∀ x, g.pullNFirst u.smooth v.smooth (cone L j k v x) = cone L i h u
    (Algebra.TensorProduct.map (AlgHom.id L L) (f.pullNFirst h.smooth k.smooth) x)
  involution : ∀ x, g.pullIFirst u.smooth v.smooth (involution L j k v x) = involution L i h u
    (Algebra.TensorProduct.map (AlgHom.id L L) (f.pullIFirst h.smooth k.smooth) x)

theorem chartNaturality (hs : (f.scalarExtension L).comp i.hom = j.hom.comp g) :
    ChartNaturality L i j f g h k u v := by
  have t := scalarNaturality f L h k
  constructor
  · intro x
    have a := congrArg Hom.pullExt hs
    rw [Hom.pullExt_comp,Hom.pullExt_comp] at a
    exact (DFunLike.congr_fun a.symm (J.extendExt L x)).trans
      (congrArg i.hom.pullExt (DFunLike.congr_fun t.ext x))
  · intro x
    have a := congrArg Hom.pullT hs
    rw [Hom.pullT_comp,Hom.pullT_comp] at a
    exact (DFunLike.congr_fun a.symm (J.extendT L x)).trans
      (congrArg i.hom.pullT (DFunLike.congr_fun t.tate x))
  · intro x
    have a := congrArg Hom.pullGrT hs
    rw [Hom.pullGrT_comp,Hom.pullGrT_comp] at a
    exact (DFunLike.congr_fun a.symm (J.extendGrT L x)).trans
      (congrArg i.hom.pullGrT (DFunLike.congr_fun t.graded x))
  · intro x
    have a := congrArg (fun p => p.pullNFirst u.smooth (k.extendField L).smooth) hs
    rw [Hom.pullNFirst_comp _ (h.extendField L).smooth,
      Hom.pullNFirst_comp _ v.smooth] at a
    exact (DFunLike.congr_fun a.symm ((k.coneFirst_extends L).equiv x)).trans
      (congrArg (i.hom.pullNFirst u.smooth (h.extendField L).smooth)
        (DFunLike.congr_fun t.cone_first x))
  · intro x
    have a := congrArg (fun p => p.pullIFirst u.smooth (k.extendField L).smooth) hs
    rw [Hom.pullIFirst_comp _ (h.extendField L).smooth,
      Hom.pullIFirst_comp _ v.smooth] at a
    exact (DFunLike.congr_fun a.symm ((k.involutionFirst_extends L).equiv x)).trans
      (congrArg (i.hom.pullIFirst u.smooth (h.extendField L).smooth)
        (DFunLike.congr_fun t.involution_first x))

end
end CharTwo.BarFunctor
