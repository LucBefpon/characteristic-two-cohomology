import CharTwo.LocalTorusOrder

/-!
# Solvability of the two contracted products

The commutator subgroup of the product lies in the contracted
subgroup, which has bounded two-power exponent under a fixed
faithful action.
-/
namespace CharTwo.AffineGroup.Torus
open Symbol
open scoped commutatorElement
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {r : ℕ} (T : G.Torus r) {η : Lattice r}

theorem half_commutator {x y : G.Point K} (hx : x ∈ T.half η) (hy : y ∈ T.half η) :
    ⁅x,y⁆ ∈ T.rising η := by
  obtain ⟨t,ht,u,hu,rfl⟩ := T.half_mem.mp hx
  obtain ⟨s,hs,v,hv,rfl⟩ := T.half_mem.mp hy
  have mul (a b c d : G.Point K) (hb : b ∈ T.rising η) (hc : c ∈ T.τ.range)
      (hd : d ∈ T.rising η) : ∃ w ∈ T.rising η, a*b*(c*d) = a*c*w := by
    exact ⟨_,(T.rising η).mul_mem (T.rising_normal η _ (T.τ.range.inv_mem hc) _ hb) hd,
      by simp only [inv_inv,mul_assoc,mul_inv_cancel_left]⟩
  obtain ⟨w,hw,he⟩ := mul t u s v hu hs hv
  obtain ⟨z,hz,hf⟩ := mul s v t u hv ht hu
  have hc : s*t = t*s := by
    obtain ⟨p,rfl⟩ := ht
    obtain ⟨q,rfl⟩ := hs
    rw [← map_mul,← map_mul,mul_comm]
  rw [commutatorElement_def,mul_assoc ((t*u)*(s*v)),← mul_inv_rev,he,hf,hc,mul_inv_rev]
  have hh := T.rising_normal η _ (T.τ.range.mul_mem ht hs) _
    ((T.rising η).mul_mem hw ((T.rising η).inv_mem hz))
  simpa only [mul_assoc] using hh

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]

theorem rising_solvable (η : Lattice r) : Group.IsSolvable (T.rising η) := by
  obtain ⟨W,π,hW,reg,hi⟩ := G.finite_faithful
  apply central_power_solvable (π := π.comp (T.rising η).subtype) (k := Module.finrank K W)
    (hi.comp Subtype.val_injective)
  intro g
  have he : g^(2^(Module.finrank K W) : ℕ) = 1 := Subtype.ext
    (hi ((T.rising_power reg g.property).trans (map_one π).symm))
  rw [he]
  exact (Subgroup.center _).one_mem

theorem half_solvable (η : Lattice r) : G.SolvableConnected (T.half η) := by
  refine ⟨T.half_closed η,T.half_connected η,Group.isSolvable_commutator_iff.mp ?_⟩
  let P := T.half η
  let U := T.rising η
  have hle : commutator P ≤ U.comap P.subtype := by
    apply Subgroup.commutator_le.mpr
    intro g _ h _
    exact T.half_commutator g.property h.property
  let k : commutator P →* U := ((P.subtype).subgroupComap U).comp (Subgroup.inclusion hle)
  let : Group.IsSolvable U := T.rising_solvable η
  exact Group.isSolvable_of_isSolvable_injective (f := k)
    fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : U => z.val) h))

end
end CharTwo.AffineGroup.Torus
