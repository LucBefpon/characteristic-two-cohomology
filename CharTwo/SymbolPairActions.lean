import CharTwo.SymbolPairGood
import CharTwo.SymbolPairModules

/-!
# Rational actions and the internal grading in the comparison

The action on every section, and the action induced on the actual
height-graded algebra, intertwine the comparison maps. For a chosen
comparison on self-Ext we retain the second, cohomological grading.
-/
namespace CharTwo.AffineGroup.Isomorphism
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {H : AffineGroup K B} (i : G.Isomorphism H)

namespace Alignment

variable {i} {F : G.Flag} {J : H.Flag} (c : i.Alignment F J)
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {X : G.AlgebraAction S} {Y : H.AlgebraAction R} {u : R ≃ₐ[K] S}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (b : F.Data) (d : J.Data) (s : G.Reductive) (t : H.Reductive)
    (h : i.Intertwines X.rep Y.rep u.toLinearEquiv)

theorem cartan_intertwines {Z : G.AlgebraAction b.Cartan} {D : H.AlgebraAction d.Cartan}
    (hb : b.Translates Z) (hd : d.Translates D) :
    i.Intertwines Z.rep D.rep (c.cartan b d s t).toLinearEquiv := by
  intro g x
  rw [Z.act_rep,D.act_rep]
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro l
  obtain ⟨l,rfl⟩ := (c.lambdaEquiv b d t).surjective l
  funext y
  change (Z.act g (c.cartan b d s t x)).val.coeff (c.lambdaEquiv b d t l) y =
    (c.cartan b d s t (D.act (i.hom.point g) x)).val.coeff (c.lambdaEquiv b d t l) y
  rw [hb,c.cartan_coeff,c.cartan_coeff,pullFunction_apply,pullFunction_apply,hd,map_mul,map_inv]

omit [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem acts_leading {Z : G.AlgebraAction (b.GrW X)}
    (hb : (b.heightFiltration X).Induced X Z)
    (m : ℤ) (x : S) (hx : x ∈ b.W X.rep m) (g : G.Point K) :
    Z.act g (b.leading X m x hx) =
      b.leading X m (X.act g x) (b.W_act X hx g) := by
  obtain ⟨_,he⟩ := hb m ⟨x,hx⟩ (G.pointDual g)
  refine (Z.act_apply _ _).trans (he.trans ?_)
  exact congrArg ((b.heightFiltration X).term m) (Subtype.ext (X.act_apply g x).symm)

omit [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem graded_intertwines {Z : G.AlgebraAction (b.GrW X)} {D : H.AlgebraAction (d.GrW Y)}
    (hb : (b.heightFiltration X).Induced X Z) (hd : (d.heightFiltration Y).Induced Y D) :
    i.Intertwines Z.rep D.rep (c.graded h b d).toLinearEquiv := by
  intro g z
  rw [Z.act_rep,D.act_rep]
  change Z.act g (c.graded h b d z) = c.graded h b d (D.act (i.hom.point g) z)
  induction z using (d.heightFiltration Y).induction with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | hom m x =>
    change Z.act g (c.graded h b d (d.leading Y m x.val x.property)) =
      c.graded h b d (D.act (i.hom.point g) (d.leading Y m x.val x.property))
    erw [c.graded_leading h b d,acts_leading b hb,acts_leading d hd,c.graded_leading h b d]
    exact congrArg ((b.heightFiltration X).term m) (Subtype.ext (h.act x.val g))

theorem ext_graded_transport (r : d.HeightIso (H.extUntwist t.smooth))
    (hr : ∀ (q : ℕ) (z : d.GrW (H.extUntwist t.smooth)),
      r.equiv z ∈ d.cartanPiece d.degree q ↔
        d.inducedPiece (H.extUntwist t.smooth) (Untwist.sub (H.FirstExtq q)) z)
    (q : ℕ) (x : b.GrW (G.extUntwist s.smooth)) :
    (c.heightIso b d s t (i.ext_intertwines s t) r).equiv x ∈ b.cartanPiece b.degree q ↔
      b.inducedPiece (G.extUntwist s.smooth) (Untwist.sub (G.FirstExtq q)) x :=
  c.heightIso_internal b d s t (i.ext_intertwines s t) r (i.extU_degree q) q (hr q) x

end Alignment
end
end CharTwo.AffineGroup.Isomorphism
