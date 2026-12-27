import PhaseTwo.RepDScLift

/-!
# Testing centrality on ground points

The two multiplication morphisms with a fixed parameter point agree
over every test ring if they agree on all ground points.
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A B R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {L : AffineGroup K B} {H : AffineGroup K A} {π : L.Hom H}

open scoped TensorProduct commutatorElement
open Algebra.TensorProduct

theorem central_of_base (sep : L.separating) (x : L.Point R)
    (hx : ∀ g : L.Point K, base R g * x = x * base R g) :
    x ∈ Subgroup.center (L.Point R) := by
  let y : L.Point (R ⊗[K] B) := ⟨includeRight⟩
  let z : L.Point (R ⊗[K] B) := Point.extend includeLeft x
  have hy (v : L.Point R) :
      Point.extend (productMap (AlgHom.id K R) v.eval) y = v :=
    Point.ext (AlgHom.ext fun b => product_right _ _ b)
  have hz (v : L.Point R) :
      Point.extend (productMap (AlgHom.id K R) v.eval) z = x :=
    Point.ext (AlgHom.ext fun b => product_left _ _ (x.eval b))
  have he : y * z = z * y := by
    apply Point.ext
    apply AlgHom.ext
    intro b
    apply sep.specialize_ext
    intro g
    have h : Point.extend (productMap (AlgHom.id K R) (base R g).eval) (y*z) =
        Point.extend (productMap (AlgHom.id K R) (base R g).eval) (z*y) := by
      rw [map_mul,map_mul,hy,hz,hx]
    exact congrArg (fun u => u.eval b) h
  apply Subgroup.mem_center_iff.mpr
  intro v
  have h := congrArg (Point.extend (productMap (AlgHom.id K R) v.eval)) he
  rwa [map_mul,map_mul,hy,hz] at h

def central_difference {M : Type} [Group M] (x : M)
    (h : ∀ g : M, ⁅g,x⁆ ∈ Subgroup.center M) : M →* M where
  toFun g := ⁅g,x⁆
  map_one' := by simp [commutatorElement_def]
  map_mul' a b := by
    have he : ⁅a*b,x⁆ = a * ⁅b,x⁆ * a⁻¹ * ⁅a,x⁆ := by
      simp only [commutatorElement_def,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
    rw [he,Subgroup.mem_center_iff.mp (h b) a,mul_inv_cancel_right,
      Subgroup.mem_center_iff.mp (h a)]

theorem difference_central (hπ : CentralIsogeny π)
    {x : L.Point R} (hx : π.point x ∈ Subgroup.center (H.Point R)) (g : L.Point R) :
    ⁅g,x⁆ ∈ Subgroup.center (L.Point R) := by
  apply hπ.central
  rw [commutatorElement_def,map_mul,map_mul,map_mul,map_inv,map_inv,
    Subgroup.mem_center_iff.mp hx,mul_inv_cancel_right,mul_inv_cancel]

def ground_difference (hπ : CentralIsogeny π)
    {x : L.Point R} (hx : π.point x ∈ Subgroup.center (H.Point R)) : L.Point K →* L.Point R :=
  (central_difference x (difference_central hπ hx)).comp (Point.extend (Algebra.ofId K R))

theorem ground_difference_ker (hπ : CentralIsogeny π)
    {x : L.Point R} (hx : π.point x ∈ Subgroup.center (H.Point R)) :
    _root_.commutator (L.Point K) ≤ (ground_difference hπ hx).ker := by
  apply Subgroup.commutator_le.mpr
  intro a _ b _
  let p := ground_difference hπ hx
  change p ⁅a,b⁆ = 1
  have hc : p a ∈ Subgroup.center (L.Point R) := difference_central hπ hx (base R a)
  rw [commutatorElement_def,map_mul,map_mul,map_mul,map_inv,map_inv,
    ← Subgroup.mem_center_iff.mp hc,mul_inv_cancel_right,mul_inv_cancel]

end PhaseTwo.Rep
