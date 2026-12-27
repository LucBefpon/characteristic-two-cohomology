import PhaseTwo.ManuscriptEarlyLongUnscale

/-! # The quadratic tangent vector and its action on coordinate functions -/

namespace PhaseTwo.Manuscript.Long
noncomputable section
open CharTwo CharTwo.Local CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep PhaseTwo.Manuscript.Local PhaseTwo.Manuscript.Local.Stabilization
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A : Type} [Field K] [CharP K 2]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    {W J I : Type} [AddCommGroup W] [Module K W] [Fintype J] [Fintype I]
    {P : Law K W J} {y : G.lie} {hy : G.rsq y = 0}

open MvPolynomial

variable (P : Law K W J)

def fieldAt (w : W) : tangentSpace (P.atVector w) :=
  ⟨(P.atVector w).toLinearMap.comp P.D.d.toLinearMap,by
    intro a b
    change P.atVector w (P.D.d (a*b)) =
      P.atVector w a * P.atVector w (P.D.d b) + P.atVector w b * P.atVector w (P.D.d a)
    rw [P.D.product,map_add,map_mul,map_mul]⟩

omit [CharP K 2] in
theorem fieldAt_dir (w : W) : coordDir P.basis (fieldAt P w) = P.sq w := by
  apply P.basis.equivFun.injective
  funext i
  change P.basis.coord i _ = P.basis.repr _ i
  rw [coordDir_coord]
  exact P.value w i

omit [CharP K 2] in
theorem coords_at (w : W) : coordVec P.basis (P.atVector w) = w :=
  coordVec_atVec _ w

omit [CharP K 2] in
theorem coords_zero : coordVec P.basis (O K J) = 0 := by
  apply P.basis.equivFun.injective
  funext i
  change P.basis.coord i _ = P.basis.coord i 0
  rw [coordVec_coord,O_X,map_zero]

omit [CharP K 2] in
theorem test [IsAlgClosed K] {a b : Q J K} (h : ∀ w, P.atVector w a = P.atVector w b) : a = b := by
  apply sub_eq_zero.mp
  apply isNilpotent_iff_eq_zero.mp
  apply (Vertex.vanishes_iff_radical K ⊥ _).mp
  intro t _
  have he : P.atVector (coordVec P.basis t) = t := atVec_coordVec _ _
  rw [map_sub,sub_eq_zero]
  exact he ▸ h (coordVec P.basis t)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem fieldAt_value [IsAlgClosed K] (v t : W → G.lie) (w : W)
    (h : DAt (fun _ : Unit => fieldAt P w) (fun a => v (coordVec P.basis a))
      (fun _ => t w))
    (l : G.lie →ₗ[K] K) {a : Q J K} (ha : ∀ b, P.atVector b a = l (v b)) :
    P.atVector w (P.D.d a) = l (t w) := by
  obtain ⟨b,hb,hb'⟩ := h l
  have e : b = a := by
    apply test P
    intro u
    rw [ha,hb]
    exact congrArg (fun t => l (v t)) (coords_at P u)
  subst b
  exact hb' ()

end
end PhaseTwo.Manuscript.Long
