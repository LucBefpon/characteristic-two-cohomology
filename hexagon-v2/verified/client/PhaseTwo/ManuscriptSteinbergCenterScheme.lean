import PhaseTwo.ManuscriptSteinbergCenterPoint

/-! # Lifting the torus criterion through nilpotent quotients in arbitrary characteristic -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}

open _root_.PhaseTwo.Rep _root_.PhaseTwo.Derived CharTwo.PhaseTwo.AC
open CharTwo.Symbol
namespace Center
variable [IsAlgClosed K] [Algebra.FiniteType K A] {x : G.Point R}

variable [IsDomain A]

theorem finite [Algebra.FiniteType K R] (hc : G.GeometricallyConnected)
    (g : Geometry d) (hx : TorusCommutes F.T x) :
    x ∈ (F.T.splitMap.hom R).range := by
  let I := (⊥ : Ideal R).radical
  let z := Ideal.Quotient.mkₐ K I
  have hz : Function.Surjective z := Ideal.Quotient.mkₐ_surjective _ _
  let := Algebra.FiniteType.isNoetherianRing K R
  obtain ⟨n,hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := I) (J := ⊥) le_rfl
    (IsNoetherian.noetherian _)
  have hnil : IsNilpotent (RingHom.ker z) :=
    ⟨n,by rw [show RingHom.ker z = I from Ideal.Quotient.mkₐ_ker K I]; exact le_bot_iff.mp hn⟩
  apply torus_nil_step g.central hx hz hnil
  apply (torus_points_iff _).mpr
  intro a ha
  rw [Point.extend_eval]
  apply (Ideal.Quotient.eq_zero_iff_mem).mpr
  apply (Vertex.vanishes_iff_radical K ⊥ _).mp
  intro f _
  exact ha (Point.extend f x) (fixed hc g (hx.extend f))

theorem scheme (hc : G.GeometricallyConnected) (g : Geometry d)
    (hx : TorusCommutes F.T x) : x ∈ ((Hull.incl F.T.τ.range).point (R := R)).range := by
  let v : G.Point x.eval.range := ⟨x.eval.rangeRestrict⟩
  let e := x.eval.range.val
  have he : Point.extend e v = x := rfl
  have hv : TorusCommutes F.T v := by
    intro t
    have hi : Function.Injective (Point.extend (G := G) e) := by
      intro a b hab
      exact Point.ext (AlgHom.ext fun b' => Subtype.ext (congrArg (fun y => y.eval b') hab))
    apply hi
    rw [map_mul,map_mul,he,extend_base]
    exact hx t
  let : Algebra.FiniteType K x.eval.range := Algebra.FiniteType.of_surjective _
    x.eval.rangeRestrict_surjective
  rw [Hull.points,← he]
  exact ((torus_points_iff _).mp (finite hc g hv)).extend e

theorem center (hc : G.GeometricallyConnected) (g : Geometry d) : CenterInTorus G :=
  ⟨F.rank,F.T,fun _ _ _ _ hx =>
    scheme hc g (fun _ => (Subgroup.mem_center_iff.mp hx _).symm)⟩


end Center

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
