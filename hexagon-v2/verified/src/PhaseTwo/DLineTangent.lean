import PhaseTwo.DLineCentral

/-! # Scheme stabilizer containment gives infinitesimal stabilizer containment -/

namespace PhaseTwo.DLine
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint Polynomial
open CharTwo.AstraSprint.Lines CharTwo.Extension.Splitting CharTwo.Extension.Integration
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}


open CharTwo.AffineGroup.AlgebraAction

variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]

theorem equation_order {U V : G.SubgroupEquations}
    (h : ∀ (R : Type) [CommRing R] [Algebra K R], U.points R ≤ V.points R) :
    V.ideal ≤ U.ideal := by
  intro a ha
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    ((V.test _ _).mp (h U.Coord U.universal) ha)

theorem tangent_equations (Y : G.AlgebraAction B) (y : B →ₐ[K] K) (v : G.lie) :
    v ∈ (Y.orbitDifferential y).ker ↔
      ∀ a ∈ (Y.schemeStabilizer y).ideal, v.val.lin (G.σ a) = 0 := by
  have gen (b : B) : v.val.lin (G.σ (Y.orbitAt y b - algebraMap K A (y b))) =
      Y.orbitDifferential y v b := by
    rw [map_sub,AlgHom.commutes,map_sub,orbitDifferential_inverse]
    rw [show v.val.lin (algebraMap K A (y b)) = 0 from
      LinearMap.congr_fun (G.jetCovector_scalar _) v,sub_zero]
  constructor
  · intro hv a ha
    change a ∈ Submodule.span A (Set.range fun b : B =>
      Y.orbitAt y b - algebraMap K A (y b)) at ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨b,rfl⟩ := ha
      rw [gen,LinearMap.mem_ker.mp hv]
      rfl
    | zero => rw [map_zero,map_zero]
    | add a b _ _ ha hb => rw [map_add,map_add,ha,hb,add_zero]
    | smul r a ha ih =>
      change v.val.lin (G.σ (r*a)) = 0
      rw [map_mul,((AffineGroup.mem_lie _).mp v.property) _ _,ih,counit_inv,counit_inv,
        (Y.schemeStabilizer y).counit a ha,mul_zero,zero_mul,zero_add]
  intro h
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro b
  rw [← gen]
  exact h _ (Ideal.subset_span (Set.mem_range_self b))

theorem tangent_order {Y : G.AlgebraAction B} {y : B →ₐ[K] K}
    {Z : G.AlgebraAction C} {z : C →ₐ[K] K}
    (h : ∀ (R : Type) [CommRing R] [Algebra K R],
      (Y.schemeStabilizer y).points R ≤ (Z.schemeStabilizer z).points R) :
    (Y.orbitDifferential y).ker ≤ (Z.orbitDifferential z).ker := by
  intro v hv
  rw [tangent_equations] at hv ⊢
  exact fun a ha => hv a (equation_order h ha)


end
end PhaseTwo.DLine
