import PhaseTwo.LineRingAdd
import PhaseTwo.LineRingFinite

/-! # Characterizing an integrating polynomial by its geometric values -/
namespace PhaseTwo.LineRing
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open SquarePair
variable {K R S T : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    [CommRing T] [Algebra K T]
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A} [CharP K 2] [Algebra.FiniteType K A]
attribute [local instance] polynomial_reduced
variable (red : G.Reductive) (p : G.Cone →ₐ[K] R)

def Geometric (q : G.Involutions →ₐ[K] R[X]) : Prop :=
  ∀ (L : Type) [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    (v : R →ₐ[K] L) (x : Null (G.extendField L)), v.comp p = LineFamily.vectors red L x →
    ∀ t : L, (sample v t).comp q =
      LineFamily.involutions red L (expPoint (red.extendField L) (scale x t))

theorem vector_scale {L : Type} [Field L] [Algebra K L] [CharP L 2]
    (x : Null (G.extendField L)) (t : L) :
    LineFamily.vectors red L (scale x t) = LineField.scalePoint (LineFamily.vectors red L x) t := by
  let := (Geometric.reductions (R := L) red).1
  have h := LineField.scale_base red L (LineField.atNull x) t
  rw [LineField.scale_null] at h
  exact h

theorem geometric_value {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    (v : R →ₐ[K] L) (x : Null (G.extendField L)) (hx : v.comp p = LineFamily.vectors red L x)
    (t : L) :
    Paired red ((sample v t).comp (ray p))
      (LineFamily.involutions red L (expPoint (red.extendField L) (scale x t))) := by
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := L) red
  rw [ray_sample,hx,← vector_scale]
  exact (paired_base red L _ _).mp (exponential (red.extendField L) (scale x t))

variable (q : G.Involutions →ₐ[K] R[X])

theorem geometric (h : Paired red (ray p) q) : Geometric red p q :=
  fun _ _ _ _ _ v x hx t => (h.map _).right (geometric_value red p v x hx t)

theorem geometric_iff [IsReduced R] : Geometric red p q ↔ Paired red (ray p) q := by
  refine ⟨fun h a => ?_,geometric red p q⟩
  apply detects (K := K)
  intro L _ _ _ _ w
  let v := w.comp CAlgHom
  obtain ⟨x,hx⟩ := (LineFamily.vectors red L).surjective (v.comp p)
  have he : sample v (w X) = w := by
    apply Polynomial.algHom_ext'
    · exact AlgHom.ext fun a => sample_C _ _ a
    exact sample_X _ _
  have hm := geometric_value red p v x hx.symm (w X)
  rw [← h L v x hx.symm,he] at hm
  exact hm a

/-- A polynomial defining the specified geometric integration, with its
group law on arbitrary test rings and its derivative on the original family. -/
structure Integrates : Prop where
  fibers : Geometric red p q
  additive : ∀ (S : Type) [CommRing S] [Algebra K S] (v : R →ₐ[K] S) (s t : S),
    value q v (s+t) = value q v s * value q v t
  tangent : ∀ a : A,
    (q (Inversion.restrict G.σ a)).coeff 1 = G.vector (p.comp G.polyD.restrict) a

theorem integrates_iff [IsReduced R] : Integrates red p q ↔ Paired red (ray p) q :=
  ⟨fun h => (geometric_iff red p q).mp h.fibers,fun h =>
    ⟨geometric red p q h,fun _ _ _ => value_add red h,velocity red h⟩⟩

theorem unique_iff [IsReduced R] :
    (∃! z, Integrates red p z) ↔ ∃! z, Paired red (ray p) z := by
  simp only [integrates_iff]

end
end PhaseTwo.LineRing
