import CharTwo.ManuscriptA
import CharTwo.TangentPoints

/-!
# Functor laws for all three sides of the evaluation and symbol squares

The polynomial and cone proofs only use pullback of linear functions on
the Lie algebra. The identities hold without reductivity or injectivity
of the evaluations.
-/
namespace CharTwo.AffineGroup.Hom
noncomputable section
set_option autoImplicit false
variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {H : AffineGroup K B} {J : AffineGroup K C}

@[simp] theorem pullI_id : (id G).pullI = AlgHom.id K G.Involutions := by
  apply AlgHom.ext
  intro x
  obtain ⟨a,rfl⟩ := Inversion.restrict_surjective G.σ x
  rfl

theorem pullI_comp (g : H.Hom J) (f : G.Hom H) :
    (g.comp f).pullI = f.pullI.comp g.pullI := by
  apply AlgHom.ext
  intro x
  obtain ⟨a,rfl⟩ := Inversion.restrict_surjective J.σ x
  rfl

variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B] [Algebra.FiniteType K C]

@[simp] theorem pullQ_id : (id G).pullQ = AlgHom.id K G.Q := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [← G.linearJet_coordLift,pullQ_linearJet]
  rfl

theorem pullQ_comp (g : H.Hom J) (f : G.Hom H) :
    (g.comp f).pullQ = f.pullQ.comp g.pullQ := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [← J.linearJet_coordLift,AlgHom.comp_apply,pullQ_linearJet,pullQ_linearJet,pullQ_linearJet]
  rfl

@[simp] theorem pullN_id : (id G).pullN = AlgHom.id K G.Cone := by
  apply AlgHom.ext
  intro x
  obtain ⟨a,rfl⟩ := G.polyD.restrict_surjective x
  rw [pullN_restrict,pullQ_id]
  rfl

theorem pullN_comp (g : H.Hom J) (f : G.Hom H) :
    (g.comp f).pullN = f.pullN.comp g.pullN := by
  apply AlgHom.ext
  intro x
  obtain ⟨a,rfl⟩ := J.polyD.restrict_surjective x
  rw [AlgHom.comp_apply,pullN_restrict,pullN_restrict,pullN_restrict,pullQ_comp]
  rfl

@[simp] theorem pullExt_id : (id G).pullExt = AlgHom.id K G.FirstExt := by
  apply AlgHom.ext
  intro x
  obtain ⟨a,rfl⟩ := G.barExt.surjective x
  rw [pullExt_barExt,pullH_id]
  rfl

theorem pullExt_comp (g : H.Hom J) (f : G.Hom H) :
    (g.comp f).pullExt = f.pullExt.comp g.pullExt := by
  apply AlgHom.ext
  intro x
  obtain ⟨a,rfl⟩ := J.barExt.surjective x
  rw [AlgHom.comp_apply,pullExt_barExt,pullExt_barExt,pullExt_barExt,pullH_comp]
  rfl

variable (s : G.Smooth) (t : H.Smooth) (u : J.Smooth)

@[simp] theorem pullNFirst_id : (id G).pullNFirst s s =
    AlgHom.id K (G.coneAction s).firstInvariants :=
  AlgHom.ext fun x => Subtype.ext (DFunLike.congr_fun pullN_id x.val)

@[simp] theorem pullIFirst_id : (id G).pullIFirst s s =
    AlgHom.id K (G.involutionAction s).firstInvariants :=
  AlgHom.ext fun x => Subtype.ext (DFunLike.congr_fun pullI_id x.val)

theorem pullNFirst_comp (g : H.Hom J) (f : G.Hom H) :
    (g.comp f).pullNFirst s u = (f.pullNFirst s t).comp (g.pullNFirst t u) :=
  AlgHom.ext fun x => Subtype.ext (DFunLike.congr_fun (pullN_comp g f) x.val)

theorem pullIFirst_comp (g : H.Hom J) (f : G.Hom H) :
    (g.comp f).pullIFirst s u = (f.pullIFirst s t).comp (g.pullIFirst t u) :=
  AlgHom.ext fun x => Subtype.ext (DFunLike.congr_fun (pullI_comp g f) x.val)

end
end CharTwo.AffineGroup.Hom

