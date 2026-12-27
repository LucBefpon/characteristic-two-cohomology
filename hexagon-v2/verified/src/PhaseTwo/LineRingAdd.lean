import PhaseTwo.LineRingField

/-! # The additive law on every test algebra over a reduced family -/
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
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A} [CharP K 2]

def value (q : G.Involutions →ₐ[K] R[X]) (v : R →ₐ[K] S) (t : S) : G.Point S :=
  ⟨(sample v t).comp (q.comp (Inversion.restrict G.σ))⟩

omit [CharP K 2] in
theorem value_extend (q : G.Involutions →ₐ[K] R[X]) (v : R →ₐ[K] S)
    (w : S →ₐ[K] T) (t : S) :
    Point.extend w (value q v t) = value q (w.comp v) (w t) := by
  apply Point.ext
  change w.comp ((sample v t).comp _) = _
  rw [← AlgHom.comp_assoc,sample_comp]
  rfl

attribute [local instance] polynomial_reduced
variable [Algebra.FiniteType K A] (red : G.Reductive)
variable {L : Type} [Field L] [Algebra K L] [CharP L 2]
variable {p : G.Cone →ₐ[K] R} {q : G.Involutions →ₐ[K] R[X]}

theorem field_value (v : R →ₐ[K] L) {x : Null (G.extendField L)}
    (hx : v.comp p = LineFamily.vectors red L x)
    {φ : (additiveLine L).Hom (G.extendField L)}
    (hφ : LineField.Canonical (red.extendField L) x φ)
    (h : Paired red (ray p) q) (t : L) :
    value q v t = G.restrictPoint L L (φ.point (linePoint L t)) := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  rw [G.restrictPoint_eval,Hom.point_eval,← field_pull red v hx hφ h]
  exact (Polynomial.eval_map (p := q (Inversion.restrict G.σ a)) v.toRingHom t).symm

theorem value_add_field [IsAlgClosed L] (h : Paired red (ray p) q)
    (v : R →ₐ[K] L) (s t : L) :
    value q v (s+t) = value q v s * value q v t := by
  obtain ⟨x,hx⟩ := (LineFamily.vectors red L).surjective (v.comp p)
  obtain ⟨φ,hφ,_⟩ := LineField.canonical_closed (red.extendField L) x
  simp only [field_value red v hx.symm hφ h,linePoint_add,map_mul]

theorem value_add_reduced [IsReduced S] (h : Paired red (ray p) q)
    (v : R →ₐ[K] S) (s t : S) :
    value q v (s+t) = value q v s * value q v t := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  apply detects (K := K)
  intro D _ _ _ _ u
  have he : Point.extend u (value q v (s+t)) =
      Point.extend u (value q v s * value q v t) := by
    rw [map_mul,value_extend,value_extend,value_extend,map_add,value_add_field red h]
  exact congrArg (fun y : G.Point D => y.eval a) he

theorem value_add [IsReduced R] (h : Paired red (ray p) q)
    (v : R →ₐ[K] S) (s t : S) :
    value q v (s+t) = value q v s * value q v t := by
  let i : R →ₐ[K] R[X][X] := CAlgHom.comp CAlgHom
  let u : R[X][X] →ₐ[K] S := sample (sample v s) t
  have he := congrArg (Point.extend u) (value_add_reduced red h i (C X) X)
  have hi : u.comp i = v := by
    apply AlgHom.ext
    intro a
    change sample (sample v s) t (C (C a)) = v a
    rw [sample_C,sample_C]
  rw [map_mul,value_extend,value_extend,value_extend,hi,map_add] at he
  exact (show u (C X) = s by rw [show u = sample (sample v s) t from rfl,sample_C,sample_X]) ▸
    (show u X = t from sample_X _ _) ▸ he

end
end PhaseTwo.LineRing
