import CharTwo.VertexTracePairing
import CharTwo.VertexInjPolynomial
import CharTwo.VertexTransfer
import CharTwo.VertexTransferDomain

/-!
# A filtered Gorenstein criterion

The polynomial ring has a finite injective bound for every module. A
graded self-duality over the parameter ring then gives the same finite
self-injective bound on a domain with symmetric shifts. Both the domain
property and the shifts transfer from the associated graded algebra.
-/

noncomputable section
namespace CharTwo.Vertex

open Regular Free
set_option autoImplicit false

variable {σ B K C R : Type} [Field K] [CommRing C] [CommRing R]
    [Algebra K C] [Algebra K R] {HC : ℤ → C → Prop} {HR : ℤ → R → Prop}
    [Fintype σ] [Fintype B] {d : ℕ} {w : B → ℕ}

namespace Free.Presentation

open MvPolynomial Injective
variable {r : σ → R} {g : B → R} (P : Presentation K HR d w r g)

include P in
theorem injective_bound [IsDomain R] (L : Grading (algebraMap K R) HR) (hw : Symmetric w) :
    InjDimLE R (Fintype.card σ) R := by
  let := (aeval (R := K) r).toRingHom.toAlgebra
  have hm (f : Poly σ K) : algebraMap (Poly σ K) R f = aeval r f := rfl
  obtain ⟨b,τ,ht⟩ := hw
  let e := LinearEquiv.ofBijective (Coind.adjoint (A := R) (P.linearCoord hm b))
    (P.adjoint_bijective hm L ht)
  exact Injective.equiv e (Coind.bound (P.moduleBasis hm) (polynomial K σ (Poly σ K)))

include P in
theorem noetherian : IsNoetherianRing R := by
  let := (aeval (R := K) r).toRingHom.toAlgebra
  let : Module.Finite (Poly σ K) R := P.finite
  exact IsNoetherianRing.of_finite (Poly σ K) R

include P in
theorem gorenstein [IsDomain R] (L : Grading (algebraMap K R) HR) (hw : Symmetric w) :
    Gorenstein R := ⟨P.noetherian,_,P.injective_bound L hw⟩

end Free.Presentation

namespace Transfer.Split

variable [Infinite K] [IsDomain C] {r : σ → C} {g : B → C}
    (A : Split K HC HR)

include A in
theorem gorenstein (G : Grading (algebraMap K C) HC) (L : Grading (algebraMap K R) HR)
    (P : Presentation K HC d w r g) (hw : Symmetric w) : Gorenstein R := by
  let := A.domain
  obtain ⟨a,b,Q⟩ := A.presentation G L P
  exact Q.gorenstein L hw

end Transfer.Split
end CharTwo.Vertex
