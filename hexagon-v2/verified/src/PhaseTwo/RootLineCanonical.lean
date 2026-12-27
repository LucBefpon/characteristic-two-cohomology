import PhaseTwo.RootField
import PhaseTwo.KernelFieldClosed

/-! # A torus-equivariant root arc is the canonical line of its tangent vector -/
namespace PhaseTwo.RootLine
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.Lattice CharTwo.AstraSprint Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 720000
open CharTwo.AstraSprint.Lines

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)
    {F : G.Flag} {a : F.P} {P : G.Point K[X]} (h : Path.Scaled F a P)

include h in
theorem path_line (ha : a ≠ 0) (v : Null G) (hv : v.val ≠ 0)
    (ht : ∀ x, (P.eval x).coeff 1 = v.val.val.lin x) (u : K) :
    Point.specializeAt u P = line red v u := by
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨hr,hd⟩ := root_structure _ _ red F d
  have hw : F.T.Weight a v.val := by
    have ht' := Path.tangent_weight h (by decide : 0 < 1) (Path.first_flat P)
    have he : Path.tangent h (by decide : 0 < 1) (Path.first_flat P) = v.val :=
      Subtype.ext (Dual.ext fun x => (Path.tangent_apply h _ _ _).trans (ht x))
    rwa [he,Nat.cast_one,one_smul] at ht'
  have hm := (d.mem_signedRoots _).mpr (hr.support _ ha _ hv hw)
  obtain ⟨c,hc,hc'⟩ := integration_arc red v
  let Q : G.Point K[X] := ⟨c.family⟩
  have hQ : Path.Scaled F a Q := by
    refine ⟨c.specialize_zero,fun t s => ?_⟩
    change F.T.τ t * c.specialize s * (F.T.τ t)⁻¹ =
      c.specialize ((character a t : K)*s)
    rw [hc',hc',← line_translate]
    have e : scale (tr v (F.T.τ t)) s = scale v ((character a t : K)*s) := by
      apply Subtype.ext
      change s • localAd (F.T.τ t) v.val = _
      rw [hw,smul_smul,mul_comm]
      rfl
    rw [line,line,e]
  have eq : P = Q := by
    apply h.unique hQ hr.support hd hm
    intro x
    rw [ht,← hc,Arc.tangent_apply]
  rw [eq]
  exact hc' u

end
end PhaseTwo.RootLine

