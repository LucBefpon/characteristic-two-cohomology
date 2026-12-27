import PhaseTwo.NormalizeLift
import PhaseTwo.ResidualSection
import CharTwo.BarGradedRestrict
import CharTwo.VertexInducedAction
import CharTwo.VertexOrbitOpenFlatCover

/-!
# An injective group comorphism containing all squares

Finiteness follows by factoring Frobenius. To verify faithful flatness,
realize the map as an orbit map. Translates of a generic free chart
cover the target because every rational point lifts.
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {H : Subgroup (G.Point K)}

open CharTwo.OrbitOpen
variable [CharP K 2] [IsAlgClosed K] {L : AffineGroup K B} {π : G.Hom L}
    {f : B →ₐ[K] A}

omit [IsAlgClosed K] in
theorem square_type [IsDomain A] [Algebra.FiniteType K A]
    (hi : Function.Injective f) (hs : Local.Squares f.toRingHom) :
    Algebra.FiniteType K B := by
  let : CharP A 2 := charP_of_injective_algebraMap (algebraMap K A).injective 2
  let := finiteType_of_pairs f.range id
    (fun a => by rw [id,CharTwo.add_self_eq_zero]; exact f.range.zero_mem)
    (fun a => by rw [id,← sq]; exact hs a)
  exact Algebra.FiniteType.of_surjective (AlgEquiv.ofInjective f hi).symm.toAlgHom
    (AlgEquiv.ofInjective f hi).symm.surjective

theorem square_finite [IsDomain A] [Algebra.FiniteType K A]
    (hi : Function.Injective f) (hs : Local.Squares f.toRingHom) :
    f.toRingHom.Finite := by
  let : CharP A 2 := charP_of_injective_algebraMap (algebraMap K A).injective 2
  let e := AlgEquiv.ofInjective f hi
  let g := e.symm.toRingHom.comp ((frobenius A 2).codRestrict f.range (fun a => hs a))
  have hf : f.toRingHom.comp g = iterateFrobenius A 2 1 :=
    RingHom.ext fun a => congrArg Subtype.val (e.apply_symm_apply _)
  apply RingHom.Finite.of_comp_finite (g := f.toRingHom) (f := g)
  rw [hf]
  exact Normalization.finite_power K 1

theorem point_bijective (hi : Function.Injective π.pull) (hs : Local.Squares π.pull.toRingHom) :
    Function.Bijective (π.point (R := K)) := by
  constructor
  · intro x y h
    exact Point.ext (Normalize.lift_unique hs (congrArg Point.eval h))
  intro y
  let := G.ε.toRingHom.domain_nontrivial
  obtain ⟨p,hp⟩ := Normalize.lift_square hi hs y.eval
    (fun _ b _ => IsAlgClosed.exists_pow_nat_eq _ (by decide : 0 < 2))
  exact ⟨⟨p⟩,Point.ext hp⟩

omit [CharP K 2] [IsAlgClosed K] in
theorem map_as_orbit (π : G.Hom L) :
    (L.leftRegular.alongHom π).orbitAt L.ε = π.pull := by
  rw [AlgebraAction.orbitAt,AlgebraAction.alongHom_point,map_inv]
  change L.leftRegular.point (1 : L.Point A).eval _ = _
  rw [leftRegular_point,inv_inv,mul_one]
  rfl

theorem square_faithful [IsDomain A] [Algebra.FiniteType K A]
    (hi : Function.Injective π.pull) (hs : Local.Squares π.pull.toRingHom) :
    FaithfullyFlat π.pull.toRingHom := by
  let := square_type hi hs
  have hc : Covers π.pull (charts π.pull) := by
    rw [← map_as_orbit]
    exact orbit_cover_domain _ _ (by rw [map_as_orbit]; exact hi)
  have h : Covers (AlgHom.id K B) (charts π.pull) := by
    apply covers_of_points
    intro p
    obtain ⟨x,hx⟩ := (point_bijective hi hs).surjective ⟨p⟩
    have he : x.eval.comp π.pull = p := congrArg Point.eval hx
    have h' := hc.comp x.eval
    rw [he] at h'
    by_contra! hz
    have hk : Ideal.span (p '' charts π.pull) ≤ ⊥ := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨s,hg,rfl⟩
      exact hz s hg
    rw [show Ideal.span (p '' charts π.pull) = ⊤ from h'] at hk
    exact top_ne_bot (le_bot_iff.mp hk)
  let := π.pull.toAlgebra
  refine ⟨flat_of_cover hc,?_⟩
  intro M _ _
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  exact h.vanish x fun s ht => chart_pure ht.2 ((map_ne_zero_iff _ hi).mpr ht.1) x hx

end
end PhaseTwo.Residual
