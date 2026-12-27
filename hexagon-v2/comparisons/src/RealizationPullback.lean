import RealizationWordIso
import RealizationMatch
import CharTwo.VertexMatrixRestriction

/-! # Pullback on the *actual* rational representation

The equality of weight spaces holds for every module. The positive
root monoid and simplicity then give the exact comparison of all
highest-weight simples for any compatible torus isomorphism.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Comparison
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice Realization
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} (e : Match d E)
variable {C : Type} [CommRing C] [Algebra L C] {H' : AffineGroup L C}
  {D' : H'.Flag} {E' : D'.Data} (e' : Match d E')
variable {N : Type} [AddCommGroup N] [Module L N] (W : H'.Representation N)

theorem pull_action (f : H.Hom H') (x : H.Point L) :
    (W.pullAlong f).onPoints x = W.onPoints (f.point x) := by
  apply LinearMap.ext
  intro w
  apply Representation.dual_ext (K := L)
  intro l
  rw [← Representation.regular_coeff,← W.regular_coeff,H.regular_apply,H'.regular_apply,
    W.pull_coeff,Hom.point_eval]

variable (i : H.Isomorphism H')
  (h : ∀ t : TorusPoints L F.rank, i.hom.point (D.T.τ (torusMap e t)) = D'.T.τ (torusMap e' t))

theorem pull_simple (ht : SimpleAction W.onPoints) :
    SimpleAction (W.pullAlong i.hom).onPoints := by
  intro S hs
  apply ht
  intro x y hy
  have he := hs (i.inv.point x) y hy
  have hx : i.hom.point (i.inv.point x) = x :=
    congrArg (fun f : H'.Hom H' => f.point x) i.right
  rwa [pull_action,hx] at he

variable [Infinite L]
include h

theorem pull_weight (a : F.P) :
    E.weights.eig (W.pullAlong i.hom).onPoints (e.wt a) =
      E'.weights.eig W.onPoints (e'.wt a) := by
  ext x
  rw [E.eig_iff,E'.eig_iff]
  constructor
  · intro hw t
    obtain ⟨s,rfl⟩ := (torusMap e').surjective t
    have hh := hw (torusMap e s)
    rw [pull_action,h,transported_char] at hh
    rwa [transported_char]
  intro hw t
  obtain ⟨s,rfl⟩ := (torusMap e).surjective t
  rw [pull_action,h,hw,transported_char,transported_char]

theorem pull_highest {w : N} {a : F.P} (hw : Highest E' W (e'.wt a) w) :
    Highest E (W.pullAlong i.hom) (e.wt a) w := by
  refine ⟨hw.nonzero,by rw [pull_weight e e' W i h];exact hw.weight,?_⟩
  intro j x hx hn
  obtain ⟨b,rfl⟩ := e.wt.surjective j
  rw [pull_weight e e' W i h] at hx
  rw [← map_sub,e.rootOrder,← e'.rootOrder,map_sub]
  exact hw.top _ _ hx hn

variable {M : Type} [AddCommGroup M] [Module L M] (V : H.Representation M)
variable [Algebra.FiniteType L B] [IsDomain B] (g : Geometry E)
  {a b : F.P} {v : M} {w : N} (hv : Highest E V (e.wt a) v)
  (hs : SimpleAction V.onPoints) (ht : SimpleAction W.onPoints)
include g hv hs ht

theorem same_weight (hw : Highest E' W (e'.wt b) w) :
    a = b ↔ ∃ u : M ≃ₗ[L] N, V.Intertwines (W.pullAlong i.hom) u.toLinearMap :=
  e.wt.injective.eq_iff.symm.trans
    (hv.iff_equivalent (pull_highest e e' W i h hw) g hs (pull_simple W i ht))

theorem normalized (hw : Highest E' W (e'.wt a) w) :
    ∃! u : M ≃ₗ[L] N, V.Intertwines (W.pullAlong i.hom) u.toLinearMap ∧ u v = w :=
  uniqueIntertwiner g hv hs (pull_highest e e' W i h hw) (pull_simple W i ht)

#print axioms pull_weight
#print axioms pull_highest
#print axioms same_weight
#print axioms normalized
end PhaseTwo.Manuscript.Forms.Comparison
