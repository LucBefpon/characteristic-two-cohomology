import PhaseTwo.AutoLiftDomain

/-! # A maximal partial automorphism has algebraic ambient extension -/
namespace PhaseTwo.AutoLift
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 520000
variable {L : Type} [Field L] {S : Subring (L × L)}
open Polynomial

namespace Graph
variable (h : Graph S)

def adjoin (x : L) : Subring (L × L) :=
  relation (aeval (R := domain S) x).toRingHom (mapEquiv h.auto)

theorem le_adjoin (x : L) : S ≤ h.adjoin x := by
  intro p hp
  let v : S := ⟨p,hp⟩
  let a := left S v
  refine ⟨C a,?_⟩
  change (aeval x (C a),aeval x ((C a).map h.auto.toRingHom)) = p
  rw [map_C,aeval_C,aeval_C]
  exact Prod.ext rfl (h.auto_spec v)

theorem mem_adjoin (x : L) : (x,x) ∈ h.adjoin x := by
  refine ⟨(X : Polynomial (domain S)),?_⟩
  change (aeval x (X : Polynomial (domain S)),aeval x (X.map h.auto.toRingHom)) = _
  rw [map_X,aeval_X]

theorem graph_adjoin {x : L} (hx : Transcendental (domain S) x) : Graph (h.adjoin x) :=
  graph_relation _ _ (transcendental_iff_injective.mp hx)

end Graph

theorem maximal_algebraic (h : Maximal Graph S) : Algebra.IsAlgebraic (domain S) L := by
  constructor
  intro x
  by_contra hx
  have hm : h.1.adjoin x ≤ S := h.2 (h.1.graph_adjoin hx) (h.1.le_adjoin x)
  have hs : (x,x) ∈ S := hm (h.1.mem_adjoin x)
  exact hx (show IsAlgebraic (domain S) (algebraMap (domain S) L (left S ⟨(x,x),hs⟩))
    from isAlgebraic_algebraMap _)

end
end PhaseTwo.AutoLift
