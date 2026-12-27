import PhaseTwo.TraceInvariant
import CharTwo.VertexRationalMaps
import CharTwo.FixedAlgebras

/-!
# Differential characterization of the Frobenius dual

An equivariant Cartier operator kills infinitesimal translates. For any
operator P linear over squares the duality pairing gives a coefficient a(x)
with C(xP(y)) = C(a(x)y). If P kills enough infinitesimal translates for
the corresponding invariants to be squares, a(x) is a square. The same
test against all x now shows that P factors through the square of C.
-/
namespace PhaseTwo.Trace
open CharTwo CharTwo.AffineGroup CharTwo.Vertex.FRegular
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {K A R : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {C : R →+ R}

def squareMap (K : Type) [Field K] [IsAlgClosed K] [CharP K 2] [Algebra K R]
    (h : FLinear 1 C) : R →ₗ[K] R where
  toFun x := C x ^ 2
  map_add' x y := by rw [map_add,AffineGroup.add_sq K]
  map_smul' a x := by
    obtain ⟨c,rfl⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < (2 : ℕ))
    change C (c^2 • x)^2 = c^2 • (C x)^2
    rw [Algebra.smul_def,map_pow,h.square,mul_pow,Algebra.smul_def,map_pow]

variable (X : G.AlgebraAction R)

theorem kills_lie [IsReduced R] (hd : G.separating) (h : FLinear 1 C)
    (hc : ∀ (g : G.Point K) x, X.act g (C x) = C (X.act g x)) (v : G.lie) (x : R) :
    C (X.rep.action v.val x) = 0 := by
  have he := (Representation.intertwines_points hd X.rep X.rep (squareMap K h)).mpr
    (fun g y => by
      rw [X.act_rep,X.act_rep]
      change X.act g (C y ^ 2) = C (X.act g y) ^ 2
      rw [map_pow,hc])
  have hv := (Bar.FiniteGroup.intertwines_all _ _ _).mp he v.val x
  change X.rep.action v.val ((C x)^2) = C (X.rep.action v.val x)^2 at hv
  apply IsNilpotent.eq_zero
  exact ⟨2,by rw [← hv,pow_two,X.lie_product,twice K]⟩

theorem factor [IsReduced R] (hd : G.separating) (h : Generator C)
    (hc : ∀ (g : G.Point K) x, X.act g (C x) = C (X.act g x))
    (P : R →+ R) (hm : ∀ x y, P (x^2*y) = x^2*P y)
    (hs : ∀ a : R, (∀ v : G.lie, (∀ y, P (X.rep.action v.val y) = 0) →
      X.rep.action v.val a = 0) → ∃ b, b^2 = a)
    {z : R} (hz : C z = 1) (y : R) : P y = P z * C y ^ 2 := by
  apply h.ext
  intro x
  let f := C.comp ((AddMonoidHom.mulLeft x).comp P)
  have hf : FLinear 1 f := by
    intro u w
    change C (x*P (u^2*w)) = u*C (x*P w)
    rw [hm,mul_left_comm,h.linear.square]
  obtain ⟨a,ha⟩ := h.spans f hf
  change ∀ w, C (x*P w) = C (a*w) at ha
  obtain ⟨b,hb⟩ := hs a (by
    intro v hv
    apply h.zero
    intro w
    have hw := kills_lie X hd h.linear hc v (a*w)
    rwa [X.lie_product,map_add,← ha,hv,mul_zero,map_zero,zero_add,mul_comm] at hw)
  rw [← hb] at ha
  rw [mul_comm (P y),ha,h.linear.square,mul_comm _ x,← mul_assoc x,mul_comm (x*P z),
    h.linear.square,ha,h.linear.square,hz,mul_one,mul_comm]

end
end PhaseTwo.Trace
