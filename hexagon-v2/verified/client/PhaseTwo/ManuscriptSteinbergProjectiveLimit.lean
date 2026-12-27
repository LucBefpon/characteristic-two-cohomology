import PhaseTwo.ManuscriptSteinbergNormalize

/-! # A projective limit over each point of the closure of a family -/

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

open CharTwo.Symbol CharTwo.Projective
namespace Flags
variable {T : G.Torus r} {η : Lattice r} {π : CharTwo.Symbol.Action K (G.Point K) M}
  {D : Set M} {H J : Subgroup (G.Point K)}

structure Limit (f : A →ₐ[K] (ι → K)) (w : ι → M) (x : A →ₐ[K] K) where
  ring : Subalgebra K (ι → K)
  scale : ι → K
  form : M →ₗ[K] K
  source : A →ₐ[K] ring
  target : pol K M →ₐ[K] ring
  φ : ring →ₐ[K] K
  source_apply : ∀ a, (source a).val = f a
  target_apply : ∀ b, (target b).val = evaluate (scale • w) b
  special : ∀ a, φ (source a) = x a
  nonzero : φ (target (coord form)) = 1

theorem limit [Module.Finite K M] [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A]
    (f : A →ₐ[K] (ι → K)) (hf : Function.Injective f)
    (w : ι → M) (hw : ∀ i, w i ≠ 0) (x : A →ₐ[K] K) :
    Nonempty (Limit f w x) := by
  let := pol_finite (K := K) (V := M)
  obtain ⟨L,hL,hk,j,hj⟩ := Vertex.point_over_zero f hf
  obtain ⟨V,hv,hx⟩ := centered x _ hj
  let P : Subalgebra K L := { V.toSubring with
    algebraMap_mem' := fun a => by rw [← (j.comp f).commutes]; exact hv _ }
  obtain ⟨c,u,hb,hu⟩ := normalize w hw j P V.mem_or_inv_mem
  let v := evaluate (K := K) (c • w)
  let S := f.range ⊔ v.range
  have : Algebra.FiniteType K S := (Subalgebra.fg_iff_finiteType S).mp
    ((Vertex.range_fg f).sup (Vertex.range_fg v))
  let p := f.codRestrict S (fun a => (le_sup_left : f.range ≤ S) ⟨a,rfl⟩)
  let q := v.codRestrict S (fun b => (le_sup_right : v.range ≤ S) ⟨b,rfl⟩)
  have hs : S ≤ P.comap j := by
    refine sup_le ?_ ?_
    · rintro _ ⟨a,rfl⟩
      exact hv a
    rintro _ ⟨b,rfl⟩
    exact hb b
  obtain ⟨z,hz,he⟩ := specialize x p (j.comp S.val) V (fun b => hs b.property) hx
  exact ⟨⟨S,c,u,p,q,z,fun _ => rfl,fun _ => rfl,hz,he _ hu⟩⟩


end Flags

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
