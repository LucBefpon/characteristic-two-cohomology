import PhaseTwo.NormalizeOrbit
import PhaseTwo.OrbitOrder

/-!
# Reduced invariant subsets and their orbit closures

The ideal of a reduced invariant subset is the intersection of the
orbit ideals it contains geometrically. On both loci only finitely many
orbit ideals occur. A stable prime is the ideal of a single orbit closure.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.ExtensionA204.FaceAndDoubleRees
open PhaseTwo.Orbit PhaseTwo.Normalize

set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K A B : Type} [Field K] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A}

theorem orbit_inter [Algebra.FiniteType K B] (X : G.AlgebraAction B)
    {ι : Type} (L : ι → Ideal B)
    (hp : ∀ p : B →ₐ[K] K, ∃ x, L x = orbitKernel X p)
    {I : Ideal B} (hr : I.IsRadical) (hi : ∀ g : G.Point K, ∀ a ∈ I, X.act g a ∈ I) :
    I = ⨅ x : ι, ⨅ (_ : I ≤ L x), L x := by
  ext b
  simp only [Submodule.mem_iInf]
  refine ⟨fun hb _ h => h hb,?_⟩
  intro hb
  rw [← hr.radical]
  apply (Vertex.vanishes_iff_radical K I b).mp
  intro p h
  obtain ⟨x,hx⟩ := hp p
  have he : I ≤ L x := by
    rw [hx]
    intro a ha
    exact (orbitKernel_mem X p a).mpr fun g => h (hi g a ha)
  have hm : b ∈ L x := hb x he
  rw [hx] at hm
  exact orbitKernel_le X p hm

theorem stable_prime [Algebra.FiniteType K B] (X : G.AlgebraAction B)
    (hf : (Set.range (fun p : B →ₐ[K] K => orbitKernel X p)).Finite)
    {I : Ideal B} (hr : I.IsPrime) (hi : ∀ g : G.Point K, ∀ a ∈ I, X.act g a ∈ I) :
    ∃ p : B →ₐ[K] K, orbitKernel X p = I := by
  let q := Ideal.Quotient.mkₐ K I
  obtain ⟨p,hp⟩ := generic_point X q hf
  refine ⟨p,hp.trans (le_antisymm ?_ ?_)⟩
  · intro b hb
    exact Ideal.Quotient.eq_zero_iff_mem.mp (orbitKernel_le X q hb)
  intro a ha
  exact (orbitKernel_mem X q a).mpr fun g => Ideal.Quotient.eq_zero_iff_mem.mpr (hi g a ha)

variable [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)

theorem cone_kernel (x : Null G) :
    coneIdeal x = orbitKernel (G.coneAction red.smooth) (coneEval x.val x.property) := by
  ext b
  rw [coneIdeal_mem red,orbitKernel_mem]
  constructor
  · intro h g
    have he := congrArg g⁻¹.eval h
    rwa [pull,orbitAt_eval,inv_inv,map_zero] at he
  intro h
  apply G.separating_of_smooth red.smooth
  intro g
  rw [pull,orbitAt_eval,h,map_zero]

theorem cone_kernel_rep (p : G.Cone →ₐ[K] K) :
    ∃ x : Null G, coneIdeal x = orbitKernel (G.coneAction red.smooth) p := by
  obtain ⟨v,hv,rfl⟩ := exists_coneEval_of_algHom G p
  exact ⟨⟨v,hv⟩,cone_kernel red _⟩

theorem group_kernel_rep (p : G.Involutions →ₐ[K] K) :
    ∃ x : Null G, groupIdeal red x = orbitKernel (G.involutionAction red.smooth) p := by
  obtain ⟨x,hx⟩ := (expEquiv red).surjective (G.involutionPoints p)
  have he : atE red x = p := by
    change G.involutionPoints.symm (expEquiv red x) = _
    rw [hx,Equiv.symm_apply_apply]
  exact ⟨x,by rw [ideal_is_kernel,he]⟩

include red in
theorem cone_inter {I : Ideal G.Cone} (hr : I.IsRadical)
    (hi : ∀ g : G.Point K, ∀ a ∈ I, (G.coneAction red.smooth).act g a ∈ I) :
    I = ⨅ x : Null G, ⨅ (_ : I ≤ coneIdeal x), coneIdeal x := by
  let : Algebra.FiniteType K G.Cone :=
    Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  exact orbit_inter _ coneIdeal (cone_kernel_rep red) hr hi

theorem group_inter {I : Ideal G.Involutions} (hr : I.IsRadical)
    (hi : ∀ g : G.Point K, ∀ a ∈ I, (G.involutionAction red.smooth).act g a ∈ I) :
    I = ⨅ x : Null G, ⨅ (_ : I ≤ groupIdeal red x), groupIdeal red x := by
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  exact orbit_inter _ (groupIdeal red) (group_kernel_rep red) hr hi

theorem group_finite :
    (Set.range (fun p : G.Involutions →ₐ[K] K =>
      orbitKernel (G.involutionAction red.smooth) p)).Finite := by
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  exact ideals_finite red d

theorem cone_finite :
    (Set.range (fun p : G.Cone →ₐ[K] K =>
      orbitKernel (G.coneAction red.smooth) p)).Finite := by
  have h : (groupClosures red).Finite := by
    apply (group_finite red).subset
    intro I hi
    obtain ⟨x,rfl⟩ := (group_mem red).mp hi
    exact ⟨atE red x,(ideal_is_kernel red x).symm⟩
  let := h.to_subtype
  have f : (Set.range (coneIdeal (G := G))).Finite :=
    Finite.of_surjective (order red) (order red).surjective
  apply f.subset
  rintro _ ⟨p,rfl⟩
  exact cone_kernel_rep red p

theorem group_prime {I : Ideal G.Involutions} (hr : I.IsPrime)
    (hi : ∀ g : G.Point K, ∀ a ∈ I, (G.involutionAction red.smooth).act g a ∈ I) :
    ∃ x : Null G, groupIdeal red x = I := by
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  obtain ⟨p,hp⟩ := stable_prime _ (group_finite red) hr hi
  obtain ⟨x,hx⟩ := group_kernel_rep red p
  exact ⟨x,hx.trans hp⟩

theorem cone_prime {I : Ideal G.Cone} (hr : I.IsPrime)
    (hi : ∀ g : G.Point K, ∀ a ∈ I, (G.coneAction red.smooth).act g a ∈ I) :
    ∃ x : Null G, coneIdeal x = I := by
  let : Algebra.FiniteType K G.Cone :=
    Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  obtain ⟨p,hp⟩ := stable_prime _ (cone_finite red) hr hi
  obtain ⟨x,hx⟩ := cone_kernel_rep red p
  exact ⟨x,hx.trans hp⟩

end PhaseTwo.ManuscriptOrbit
end
