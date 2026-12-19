import CharTwo.SymbolPairFiltered

/-!
# Transport of any chosen isomorphisms in Theorem B

The algebra identifications in the theorem need not be chosen canonically.
Conjugating a particular choice by the comparison maps produces compatible
choices for the other presentation. The internal degree condition transports
for any pair of corresponding subspaces.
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

def upperIso (r : d.UpperIso Y) : b.UpperIso X where
  equiv := ((c.upperEquiv h).symm.trans r.equiv).trans (c.monoidAlgebra b d t)
  weight a x := by
    obtain ⟨a,rfl⟩ := c.e.surjective a
    obtain ⟨x,rfl⟩ := (c.upperEquiv h).surjective x
    simp only [AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply]
    refine ((c.weight b d h a x.val).trans (r.weight a x)).trans ?_
    rw [(c.lambdaEquiv b d t).surjective.forall]
    exact forall_congr' fun l => by rw [c.monoid_coeff,c.lambdaEquiv_val,ne_eq,ne_eq,c.e.injective.eq_iff]

omit [Algebra.FiniteType K A] in
theorem upperIso_compat (r : d.UpperIso Y) (x : Y.upperFixed J) :
    (c.upperIso b d t h r).equiv (c.upperEquiv h x) = c.monoidAlgebra b d t (r.equiv x) := by
  simp only [upperIso,AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply]

omit [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem leading_inverse (m : ℤ) (x : R) (hx : u x ∈ b.W X.rep m) :
    (c.graded h b d).symm (b.leading X m (u x) hx) =
      d.leading Y m x ((c.W b d h m x).mp hx) :=
  (c.graded h b d).symm_apply_eq.mpr (c.graded_leading h b d m x _).symm

def heightIso (r : d.HeightIso Y) : b.HeightIso X where
  equiv := ((c.graded h b d).symm.trans r.equiv).trans (c.cartan b d s t)
  height m z := by
    obtain ⟨z,rfl⟩ := (c.graded h b d).surjective z
    rw [AlgEquiv.trans_apply,AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply,c.cartan_height,
      r.height,c.graded_height]
  action m x hx g l y := by
    obtain ⟨l,rfl⟩ := (c.lambdaEquiv b d t).surjective l
    obtain ⟨x,rfl⟩ := u.surjective x
    have hx' := (c.W b d h m x).mp hx
    have hxu : u (Y.act (i.hom.point g) x) ∈ b.W X.rep m :=
      (c.W b d h m _).mpr (d.W_act Y hx' _)
    have hl : b.leading X m (X.act g (u x)) (b.W_act X hx g) =
        b.leading X m (u (Y.act (i.hom.point g) x)) hxu :=
      congrArg ((b.heightFiltration X).term m) (Subtype.ext (h.act x g))
    simp only [AlgEquiv.trans_apply,hl,c.leading_inverse,c.cartan_coeff,pullFunction_apply]
    rw [map_mul,map_inv]
    exact r.action m x hx' (i.hom.point g) l (i.hom.point y)

theorem heightIso_compat (r : d.HeightIso Y) (z : d.GrW Y) :
    (c.heightIso b d s t h r).equiv (c.graded h b d z) = c.cartan b d s t (r.equiv z) := by
  simp only [heightIso,AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply]

theorem heightIso_internal (r : d.HeightIso Y) {U : Submodule K R} {V : Submodule K S}
    (he : ∀ x, u x ∈ V ↔ x ∈ U) (q : ℤ)
    (hr : ∀ z, r.equiv z ∈ d.cartanPiece d.degree q ↔ d.inducedPiece Y U z) (x : b.GrW X) :
    (c.heightIso b d s t h r).equiv x ∈ b.cartanPiece b.degree q ↔ b.inducedPiece X V x := by
  obtain ⟨z,rfl⟩ := (c.graded h b d).surjective x
  rw [c.heightIso_compat,c.cartan_degree,hr,c.graded_induced h b d he]

end Alignment
end
end CharTwo.AffineGroup.Isomorphism
