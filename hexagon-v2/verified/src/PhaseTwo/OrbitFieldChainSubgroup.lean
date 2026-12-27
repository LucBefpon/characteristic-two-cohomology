import PhaseTwo.OrbitFieldChainDetect
import CharTwo.GeoBase

/-! # Constructing the reduced subgroup by universal points under geometric reducedness -/

namespace PhaseTwo.OrbitFieldChain
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
variable (U : G.SubgroupEquations)
    {S : Type} [CommRing S] [Algebra K S]


def universal : G.Point (A ⧸ U.ideal.radical) :=
  ⟨Ideal.Quotient.mkₐ K U.ideal.radical⟩

theorem universal_mem : universal U ∈ U.points _ :=
  (U.test _ _).mpr fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.le_radical ha)

theorem recover {x : G.Point S} (hx : U.ideal.radical ≤ RingHom.ker x.eval.toRingHom) :
    ∃ f : (A ⧸ U.ideal.radical) →ₐ[K] S, Point.extend f (universal U) = x :=
  ⟨Ideal.Quotient.liftₐ _ x.eval (fun _ ha => hx ha),rfl⟩

theorem rad_inv {x : G.Point S} (hx : U.ideal.radical ≤ RingHom.ker x.eval.toRingHom) :
    U.ideal.radical ≤ RingHom.ker (x⁻¹).eval.toRingHom := by
  let := reduced_quotient U.ideal
  have h := kills_radical ((U.test _ _).mp ((U.points _).inv_mem (universal_mem U)))
  obtain ⟨f,rfl⟩ := recover U hx
  rw [← map_inv]
  intro a ha
  change f (((universal U)⁻¹).eval a) = 0
  rw [show ((universal U)⁻¹).eval a = 0 from h ha,map_zero]

theorem rad_one (S : Type) [CommRing S] [Algebra K S] :
    U.ideal.radical ≤ RingHom.ker (1 : G.Point S).eval.toRingHom := by
  have h := kills_radical ((U.test K _).mp (U.points K).one_mem)
  intro a ha
  change algebraMap K S (G.ε a) = 0
  rw [show G.ε a = 0 from h ha,map_zero]

variable [Algebra.FiniteType K A]
    (geom : IsReduced (AlgebraicClosure K ⊗[K] (A ⧸ U.ideal.radical)))

include geom in
theorem rad_mul {x y : G.Point S}
    (hx : U.ideal.radical ≤ RingHom.ker x.eval.toRingHom)
    (hy : U.ideal.radical ≤ RingHom.ker y.eval.toRingHom) :
    U.ideal.radical ≤ RingHom.ker (x*y).eval.toRingHom := by
  let D := A ⧸ U.ideal.radical
  let := reduced_quotient U.ideal
  let := Geometric.reduced_tensor (R := D) geom
  let l : D →ₐ[K] D ⊗[K] D := includeLeft
  let r : D →ₐ[K] D ⊗[K] D := includeRight
  let u := Point.extend l (universal U)
  let v := Point.extend r (universal U)
  have hu : u ∈ U.points _ := U.extend _ _ (universal_mem U)
  have hv : v ∈ U.points _ := U.extend _ _ (universal_mem U)
  have h := kills_radical ((U.test _ _).mp ((U.points _).mul_mem hu hv))
  obtain ⟨f,rfl⟩ := recover U hx
  obtain ⟨g,rfl⟩ := recover U hy
  let t := productMap f g
  have he : Point.extend t (u*v) = Point.extend f (universal U) * Point.extend g (universal U) := by
    rw [map_mul]
    exact congrArg₂ (· * ·)
      (Point.ext (AlgHom.ext fun a => product_left f g ((universal U).eval a)))
      (Point.ext (AlgHom.ext fun a => product_right f g ((universal U).eval a)))
  rw [← he]
  intro a ha
  change t ((u*v).eval a) = 0
  rw [show (u*v).eval a = 0 from h ha,map_zero]

def reduction (h : IsReduced (AlgebraicClosure K ⊗[K] (A ⧸ U.ideal.radical))) : G.SubgroupEquations where
  ideal := U.ideal.radical
  points S _ _ := {
    carrier := {g | U.ideal.radical ≤ RingHom.ker g.eval.toRingHom}
    one_mem' := rad_one U S
    mul_mem' := rad_mul U h
    inv_mem' := rad_inv U }
  test _ _ _ _ := Iff.rfl

theorem reduction_kernel :
    RingHom.ker (reduction U geom).incl.pull.toRingHom = U.ideal.radical :=
  (reduction U geom).kernel

theorem reduction_fixed (a : A) : a ∈ right G U.ideal.radical ↔ (reduction U geom).incl.RightFixed a :=
  right_iff (reduction U geom) a

end
end PhaseTwo.OrbitFieldChain
