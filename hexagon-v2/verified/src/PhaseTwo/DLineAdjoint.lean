import PhaseTwo.DLineScalar
import PhaseTwo.DLineTest

/-! # The line acts on the full tangent space over all test rings -/

namespace PhaseTwo.DLine
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint Polynomial
open CharTwo.AstraSprint.Lines CharTwo.Extension.Splitting CharTwo.Extension.Integration
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}


open scoped TensorProduct
open Algebra.TensorProduct

variable {B R S : Type} [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

theorem test_fixed {D : AffineGroup K B} (f : D.Hom G) (hd : D.separating)
    (v : A →ₗ[K] R) (h : ∀ p : D.Point K, G.adj (base R (f.point p))⁻¹ v = v)
    (p : D.Point R) : G.adj (f.point p)⁻¹ v = v := by
  let i : R →ₐ[K] R ⊗[K] B := includeLeft
  let j : D.Point (R ⊗[K] B) := ⟨includeRight⟩
  let w := i.toLinearMap.comp v
  have hv (x : D.Point R) :
      let e := productMap (AlgHom.id K R) x.eval
      e.toLinearMap.comp w = v ∧
      e.toLinearMap.comp (G.adj (f.point j)⁻¹ w) = G.adj (f.point x)⁻¹ v := by
    let e := productMap (AlgHom.id K R) x.eval
    have hl : e.toLinearMap.comp w = v := LinearMap.ext fun a => product_left _ _ (v a)
    have hr : Point.extend e (f.point j) = f.point x :=
      congrArg f.point (show Point.extend e j = x from Point.ext (AlgHom.ext (product_right _ _)))
    refine ⟨hl,?_⟩
    rw [adj_extend,map_inv,hr,hl]
  have he : G.adj (f.point j)⁻¹ w = w := by
    apply LinearMap.ext
    intro a
    apply hd.specialize_ext
    intro x
    obtain ⟨h₀,h₁⟩ := hv (base R x)
    exact LinearMap.congr_fun (h₁.trans ((h x).trans h₀.symm)) a
  obtain ⟨h₀,h₁⟩ := hv p
  rw [he,h₀] at h₁
  exact h₁.symm

def CommutesWith (x : G.lie) (v : A →ₗ[K] R) : Prop :=
  G.conv (G.scalarLie R x) v + G.conv v (G.scalarLie R x) = 0

variable [CharP K 2] [Algebra.FiniteType K A]

theorem field_bracket (x z : G.lie) :
    CommutesWith x z.val.lin ↔ G.model.ad x z = 0 := by
  have he : (G.model.ad x z).val.lin =
      G.conv (G.scalarLie K x) z.val.lin + G.conv z.val.lin (G.scalarLie K x) := by
    rw [G.model_ad]
    rfl
  rw [CommutesWith,← he]
  exact ⟨fun h => Subtype.ext (Dual.ext (LinearMap.congr_fun h)),fun h => h ▸ rfl⟩

theorem bracket_specialize {x : G.lie} {v : A →ₗ[K] R} (hv : DerivesAt (1 : G.Point R) v)
    (hc : CommutesWith x v) (u : R →ₗ[K] K) :
    G.model.ad x ⟨Dual.ofLin G (u.comp v),hv.specialize u⟩ = 0 := by
  rw [← field_bracket]
  have h (t : A ⊗[K] A) : u (pair (G.scalarLie R x) v t + pair v (G.scalarLie R x) t) =
      pair (G.scalarLie K x) (u.comp v) t + pair (u.comp v) (G.scalarLie K x) t := by
    induction t using TensorProduct.inductionOn with
    | add s t hs ht =>
      simp only [map_add] at hs ht ⊢
      rw [add_add_add_comm,hs,ht,add_add_add_comm]
    | tmul a b =>
      rw [pair_tmul,pair_tmul,pair_tmul,pair_tmul,map_add]
      change u (algebraMap K R (x.val.lin a) * v b) + u (v a * algebraMap K R (x.val.lin b)) =
        x.val.lin a * u (v b) + u (v a) * x.val.lin b
      rw [mul_comm (v a),mul_comm (u _),← Algebra.smul_def,← Algebra.smul_def,
        map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  apply LinearMap.ext
  intro a
  exact ((h (G.Δ a)).symm.trans (congrArg u (LinearMap.congr_fun hc a))).trans (map_zero u)


end
end PhaseTwo.DLine
