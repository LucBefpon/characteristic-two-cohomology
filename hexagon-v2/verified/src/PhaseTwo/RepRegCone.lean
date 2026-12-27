import PhaseTwo.RepRegAffine
import PhaseTwo.RepJetReduced
import CharTwo.LocalNilOrbit

/-!
# Restricting an ambient polynomial chart to the reduced restricted nullcone

The source equations are detected by a family of linear maps with injective
special fibre. This avoids scheme-theoretic regularity assumptions on the
original square equations.
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S A B : Type} [Field K] [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K A] [Algebra K B]
open CharTwo.AffineGroup.OrbitRank Module
variable {U V W : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    {ι : Type} {x : R →ₐ[K] K} {v : ι → tangentSpace x}
    {f g : (R →ₐ[K] K) → V} {df dg : ι → V}

open CharTwo.AffineGroup
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {G : AffineGroup K A}

omit [IsAlgClosed K] in
theorem cone_factor (y : G.lie) :
    (∃ t : G.Cone →ₐ[K] K, t.comp G.polyD.restrict = atVec G.lieBasis y) ↔ G.rsq y = 0 := by
  refine ⟨?_,fun h => ⟨coneEval y h,rfl⟩⟩
  rintro ⟨t,ht⟩
  apply (G.cone_equations y).mp
  intro a ha
  change atVec G.lieBasis y a = 0
  rw [← ht,AlgHom.comp_apply,
    show G.polyD.restrict a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]

variable [Algebra.FiniteType K S] [Algebra.FiniteType K B] [IsReduced B]
    {u : B →ₐ[K] K} {q : S →ₐ[K] B}

theorem DAt.etale_cone [Module.Finite K U]
    {w : ι → tangentSpace (u.comp q)} {Y : (S →ₐ[K] K) → G.lie} {dY : ι → G.lie}
    (hf : DAt w Y dY) (hw : Function.Bijective w) (hd : Function.Bijective dY)
    (hs : InfSmooth K S) (hq : Function.Surjective q)
    (a : (S →ₐ[K] K) → U) (T : (S →ₐ[K] K) → U →ₗ[K] G.lie)
    (hT : ∀ v, Reg (fun z => T z v)) (hi : Function.Injective (T (u.comp q)))
    (ha : ∀ z, a z = 0 ↔ ∃ b : B →ₐ[K] K, b.comp q = z)
    (he : ∀ z, G.rsq (Y z) = 0 ↔ T z (a z) = 0) :
    ∃ ψ : G.Cone →ₐ[K] B, (∀ b : B →ₐ[K] K,
      (b.comp ψ).comp G.polyD.restrict = atVec G.lieBasis (Y (b.comp q))) ∧
      JetAt ψ u := by
  let := G.polyD.cone_reduced
  obtain ⟨φ,hφ,hj⟩ := hf.etale G.lieBasis hw hd hs
  have hk : RingHom.ker G.polyD.restrict ≤ RingHom.ker (q.comp φ) := by
    intro p hp
    change (q.comp φ) p = 0
    apply IsNilpotent.eq_zero
    apply (Vertex.vanishes_iff_radical K ⊥ _).mp
    intro b _
    have hz : G.rsq (Y (b.comp q)) = 0 := (he _).mpr (by
      rw [(ha _).mpr ⟨b,rfl⟩,map_zero])
    obtain ⟨t,ht⟩ := (cone_factor _).mpr hz
    change ((b.comp q).comp φ) p = 0
    rw [hφ,← ht,AlgHom.comp_apply,RingHom.mem_ker.mp hp,map_zero]
  let ψ := AlgHom.liftOfSurjective _ G.polyD.restrict_surjective _ hk
  have hψ : ψ.comp G.polyD.restrict = q.comp φ := AlgHom.liftOfSurjective_comp _ _ _ _
  obtain ⟨t,ht,ht'⟩ := reg_injective_open hT hi
  refine ⟨ψ,fun b => ?_,jet_reduced_open hj hψ.symm G.polyD.restrict_surjective hq ht ?_⟩
  · rw [AlgHom.comp_assoc,hψ,← AlgHom.comp_assoc,hφ]
  intro z p hz hzp
  have hz' := (cone_factor _).mp ⟨p,hzp.symm.trans (hφ z)⟩
  apply (ha _).mp
  exact ht' z hz (((he z).mp hz').trans (map_zero _).symm)


end PhaseTwo.Rep
