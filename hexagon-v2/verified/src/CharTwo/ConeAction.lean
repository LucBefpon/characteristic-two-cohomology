import CharTwo.Adjoint

/-! # The adjoint action on the restricted nullcone and its reduction -/
namespace CharTwo.AffineGroup
noncomputable section
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
variable {K A B R S : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [CommRing S] [Algebra K S] (G : AffineGroup K A)

theorem vector_comp (f : R →ₐ[K] S) (p : G.Q →ₐ[K] R) :
    G.vector (f.comp p) = f.toLinearMap.comp (G.vector p) := rfl

def conePoints [IsReduced R] :
    (G.Cone →ₐ[K] R) ≃ {v : A →ₗ[K] R // DerivesAt (1 : G.Point R) v ∧ G.conv v v = 0} where
  toFun p := ⟨G.vector (p.comp G.polyD.restrict), G.vector_derives _,
    (G.vector_reduced_equations _).mp (by
      intro x hx
      have he : G.polyD.restrict x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
      exact (congrArg p he).trans (map_zero _))⟩
  invFun v := Ideal.Quotient.liftₐ _ (G.ofVector v.val) (fun _ hx =>
    (G.vector_reduced_equations _).mpr (by
      rw [vector_ofVector G v.property.1, v.property.2]) hx)
  left_inv p := by
    apply AlgHom.ext
    intro x
    obtain ⟨a, rfl⟩ := G.polyD.restrict_surjective x
    exact DFunLike.congr_fun (G.ofVector_vector (p.comp G.polyD.restrict)) a
  right_inv v := Subtype.ext (G.vector_ofVector v.property.1)

def adjCoact : G.Q →ₐ[K] G.Q ⊗[K] A :=
  G.ofVector (G.adj (G.input G.Q) (G.vector includeLeft))

theorem adjCoact_vector :
    G.vector G.adjCoact = G.adj (G.input G.Q) (G.vector includeLeft) :=
  G.vector_ofVector (G.adj_derives _ (G.vector_derives _))

theorem adj_eval (p : G.Q →ₐ[K] R) (g : G.Point R) :
    G.vector (actValue G.adjCoact p g) = G.adj g (G.vector p) := by
  let f := productMap p g.eval
  have hl : f.comp (includeLeft (S := K) (A := G.Q) (B := A)) = p := AlgHom.ext (product_left _ _)
  have hr : Point.extend f (G.input G.Q) = g := Point.ext (AlgHom.ext (product_right _ _))
  change G.vector (f.comp G.adjCoact) = _
  rw [vector_comp, adjCoact_vector, adj_extend, hr, ← vector_comp, hl]

def adjoint : G.AlgebraAction G.Q where
  ρ := G.adjCoact
  one p := G.vector_injective (by rw [adj_eval, adj_one])
  mul p g h := G.vector_injective (by rw [adj_eval, adj_eval, adj_eval, adj_mul])

theorem adjoint_point (p : G.Q →ₐ[K] R) (g : G.Point R) :
    G.vector (G.adjoint.point p g) = G.adj g (G.vector p) := G.adj_eval p g

theorem adjoint_act (g : G.Point K) :
    G.adjoint.act g = (conjugate g).pullQ := by
  apply G.vector_injective
  rw [AlgebraAction.act, adjoint_point, adj_base, ← Hom.vector_pull]
  rfl

theorem adjoint_stable : G.adjoint.Preserves G.polyD.equations := by
  intro R _ _ _ p g h
  rw [G.vector_equations] at h ⊢
  rw [adjoint_point, adj_product, h, adj_zero]

variable (s : G.Smooth)

def coneAction : G.AlgebraAction G.Cone :=
  G.adjoint.reducedAction _ s G.adjoint_stable

theorem cone_equivariant : G.adjoint.Equivariant (G.coneAction s) G.polyD.restrict :=
  G.adjoint.reduced_equivariant _ s G.adjoint_stable

theorem cone_point (p : G.Cone →ₐ[K] R) (g : G.Point R) :
    G.vector (((G.coneAction s).point p g).comp G.polyD.restrict) =
      G.adj g (G.vector (p.comp G.polyD.restrict)) := by
  rw [G.cone_equivariant s p g, adjoint_point]

theorem cone_act (g : G.Point K) : (G.coneAction s).act g = actN g := by
  apply AlgHom.ext
  intro a
  obtain ⟨a, rfl⟩ := G.polyD.restrict_surjective a
  rw [AlgebraAction.Equivariant.on_act (G.cone_equivariant s), G.adjoint_act]
  rfl

theorem cone_invariants :
    (G.coneAction s).firstInvariants = (G.coneAction s).lieInvariants :=
  AlgebraAction.first_eq_lie _

namespace Hom
variable {G} [Algebra.FiniteType K B] {H : AffineGroup K B} (f : G.Hom H) (t : H.Smooth)

theorem adjoint_over : G.adjoint.Over H.adjoint f f.pullQ := by
  intro R _ _ p g
  apply H.vector_injective
  rw [vector_pull, adjoint_point, adjoint_point, adj_pull, vector_pull]

theorem cone_over : (G.coneAction s).Over (H.coneAction t) f f.pullN := by
  intro R _ _ p g
  apply AlgHom.ext
  intro x
  obtain ⟨x, rfl⟩ := H.polyD.restrict_surjective x
  rw [AlgHom.comp_apply, pullN_restrict, ← AlgHom.comp_apply, G.cone_equivariant s _ _,
    ← AlgHom.comp_apply, f.adjoint_over _ _, ← AlgHom.comp_apply ((H.coneAction t).point _ _),
    H.cone_equivariant t _ _]
  rfl

theorem pullN_invariant {a : H.Cone} (h : a ∈ (H.coneAction t).firstInvariants) :
    f.pullN a ∈ (G.coneAction s).firstInvariants :=
  AlgebraAction.Over.pull_first (f.cone_over s t) h

end Hom
end
end CharTwo.AffineGroup
