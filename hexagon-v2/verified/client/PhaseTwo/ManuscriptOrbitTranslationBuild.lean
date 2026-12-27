import PhaseTwo.ManuscriptOrbitTranslationDiagram

/-!
# Dual families with ambient generators

The coproduct of the lifted averaging element provides all generators
in the original orbit ring, even when proving the assertion for its
normalization.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Translation

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}


variable {j : D.Hom Y} {L : Subalgebra K A} {φ : A →ₐ[K] L} {f : C →ₐ[K] L}

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]
    {red : Y.Reductive} {y : Null Y}

theorem Central.diagram (h : Central j (expPoint red y).val)
    (m : Average D (shift j (expPoint red y).val))
    (hφ : ∀ b, (φ b).val = fromOrbit red y b) (hle : L ≤ orbit_normal red y)
    (hf : ∀ c, Fixed j (f c).val)
    (hp : ∀ a : L, ∃ c, (f c).val = project j m.μ a.val) :
    ∃ e : Diagram j (shift j (expPoint red y).val) L φ f, e.μ 1 = 1 := by
  let n := (expPoint red y).val
  let z := shift j n
  let g := rightPoint B Y.generic
  let d := leftPoint D A
  let v := (co j).comp L.val
  let w : L →ₐ[K] B ⊗[K] A := includeRight.comp L.val
  have he {R : Type} [CommRing R] [Algebra K R] (x : Y.Point R) :
      value Y φ (x.eval.comp L.val) = conjugated n x := by
    apply Point.ext
    apply AlgHom.ext
    intro b
    change x.eval (φ b).val = _
    rw [hφ,fromOrbit_eval]
  have ht : value Y φ v = Point.extend d.eval z * value Y φ w := by
    rw [show value Y φ v = conjugated n (g * j.point d) from he _,
      show value Y φ w = conjugated n g from he _]
    exact h.translate _ _
  choose p hproj using hp
  refine ⟨⟨m.μ,p,ht,hf,hproj,?_⟩,m.one⟩
  obtain ⟨s,hs⟩ := TensorProduct.exists_finset (Y.Δ m.norm)
  let u (i : A × A) := φ i.1
  let b (i : A × A) := Y.σ i.2
  have hz : ∑ i ∈ s, co j (u i).val * (1 ⊗ₜ[K] (φ (b i)).val) =
      z.eval m.norm ⊗ₜ[K] 1 := by
    have hh : value Y φ v * (value Y φ w)⁻¹ = Point.extend d.eval z := by
      rw [ht,mul_inv_cancel_right]
    change _ = (Point.extend d.eval z).eval m.norm
    rw [← hh,Point.mul_eval,hs,map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [productMap_apply_tmul,Point.inv_eval]
      rfl
  refine ⟨↥s,inferInstance,fun i => u i.val,fun i => b i.val,fun a => ?_⟩
  refine (Finset.sum_attach s (fun i => f (p (u i * a)) * φ (b i))).trans ?_
  apply Subtype.ext
  change L.val (∑ i ∈ s, f (p (u i * a)) * φ (b i)) = _
  refine Eq.trans ?_ (h.identity m (hle a.property))
  change _ = slice (against m.μ (z.eval m.norm)) (co j a.val)
  rw [slice_against,← hz,Finset.sum_mul,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_right_comm,← map_mul,sliced_mul,map_mul]
  exact congrArg (· * (φ (b i)).val) (hproj (u i * a))

end PhaseTwo.ManuscriptOrbit.Translation
