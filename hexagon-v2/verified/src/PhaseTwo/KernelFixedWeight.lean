import PhaseTwo.KernelFixedTest
import PhaseTwo.RepDTorus
import CharTwo.VertexSchemeB

/-! # Fixed weight spaces for the whole central kernel

At a given weight, the existence of one nonzero invariant forces every vector
of that weight, in every other algebra action, to be invariant.
-/
namespace PhaseTwo.KernelExact
noncomputable section
open CharTwo CharTwo.AffineGroup
open Algebra.TensorProduct
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {H : AffineGroup K A} {G : AffineGroup K B} {π : H.Hom G}
  {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
  {X : H.AlgebraAction R} {Y : H.AlgebraAction S}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
  (red : H.Reductive) (hπ : CentralIsogeny π)

include red hπ

theorem transfer {F : H.Flag} (d : F.Data) {a : F.P} {y : S}
    (hy : y ∈ d.weight Y.rep a) (hn : y ≠ 0) (hf : y ∈ π.kernelFixed Y)
    {x : R} (hx : x ∈ d.weight X.rep a) :
    x ∈ π.kernelFixed X := by
  rw [test_fixed] at hf ⊢
  rw [← d.schemeWeight_eq] at hy hx
  intro D _ _ g hg
  obtain ⟨t,rfl⟩ := Rep.centralizer_torus red F.maximal (x := g)
    (fun _ => (Subgroup.mem_center_iff.mp (hπ.central D g hg) _).symm)
  have h := (hy D t).symm.trans (hf D _ hg)
  obtain ⟨p,hp⟩ := Module.Projective.exists_dual_eq_one K hn
  have he := congrArg (Bar.FiniteGroup.slice p) h
  rw [Bar.FiniteGroup.slice_simple,Bar.FiniteGroup.slice_simple,hp,one_smul,one_smul] at he
  exact (hx D t).trans (congrArg (· ⊗ₜ[K] x) he)

theorem lift {f : R →ₐ[K] S} (he : X.Equivariant Y f)
    {y : S} (hf : y ∈ π.kernelFixed Y) (hr : y ∈ f.range) :
    ∃ x ∈ π.kernelFixed X, f x = y := by
  obtain ⟨F⟩ := flag_existence K _ red
  obtain ⟨d⟩ := F.data_exists red
  let a := d.split X.rep
  let b := d.split Y.rep
  obtain ⟨x,hx⟩ := AlgHom.mem_range f |>.mp hr
  have hl (i : F.P) : ∃ v ∈ π.kernelFixed X, f v = b.proj i y := by
    by_cases hn : b.proj i y = 0
    · exact ⟨0,Subalgebra.zero_mem _,(map_zero _).trans hn.symm⟩
    have hm : b.proj i y ∈ π.kernelFixed Y :=
      b.proj_mem (S := (π.kernelFixed Y).toSubmodule) (fun g _ => stable π Y g) hf i
    refine ⟨a.proj i x,transfer red hπ d (b.weight_proj i y) hn hm (a.weight_proj i x),?_⟩
    rw [← hx]
    exact a.natural b f.toLinearMap (fun t _ z => (he.on_rep (H.pointDual t) z).symm) i x
  choose v hv hmap using hl
  exact ⟨∑ i ∈ b.support y, v i,Subalgebra.sum_mem _ (fun i _ => hv i),by
    rw [map_sum]
    exact (Finset.sum_congr rfl (fun i _ => hmap i)).trans (b.sum_proj y)⟩

end
end PhaseTwo.KernelExact
