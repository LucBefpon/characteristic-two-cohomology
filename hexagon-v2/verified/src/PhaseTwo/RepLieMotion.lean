import PhaseTwo.RepLieMoves
import PhaseTwo.RepLieAmbient
import CharTwo.SymbolRootLines
import CharTwo.LocalDifferentialCharacter

/-!
# Toral and root directions on a split group

At a weight vector the toral orbit direction is a dilation. All remaining
directions are integrated by products of the given additive root lines.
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

open CharTwo.AffineGroup CharTwo.Local
variable [CharP K 2] [Algebra.FiniteType K A] {G : AffineGroup K A}
    {y : G.lie} {hy : G.rsq y = 0}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
variable [IsAlgClosed K] {F : G.Flag} {d : F.Data} {a : F.P}

theorem signed_motion (rank : d.RootRank) (hr : d.NoDouble)
    (i : d.signedRoots) (l : U →ₗ[K] K) :
    CanMove y (fun u => l u • G.model.ad y (d.signedVector i)) := by
  let r := rank.lines hr
  have hex : ∃ p : F.Parameter i.val, p.vector ≠ 0 := by
    rcases (d.mem_signedRoots _).mp i.property with h|h
    · exact ⟨_,r.upper_ne _ h⟩
    suffices h : ∃ p : F.Parameter (- - i.val), p.vector ≠ 0 by rwa [neg_neg] at h
    exact ⟨_,r.lower_ne _ h⟩
  obtain ⟨p,hp⟩ := hex
  obtain ⟨c,hc⟩ := rank.spans (d.signedRoot_ne i) p.vector_weight hp (d.signedVector_weight i)
  have h := CanMove.parameter (y := y) p (c • l)
  simp only [hc,map_smul,smul_smul]
  simpa only [LinearMap.smul_apply,smul_eq_mul,mul_comm c] using h

theorem weight_motion (rank : d.RootRank) (hr : d.NoDouble)
    (h : F.T.Weight a y) (hy : G.rsq y = 0) : Nonempty (LieMotion y) := by
  obtain ⟨e,he⟩ := d.rootEmbedding.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr rank.onto)
  let j := e.comp (adSection hy)
  let t := (subgroupLie F.T.τ.range).subtype.comp ((LinearMap.fst K _ _).comp j)
  let l (i : d.signedRoots) : orbitImage y →ₗ[K] K :=
    (LinearMap.proj i).comp ((LinearMap.snd K _ _).comp j)
  let L (i : d.signedRoots) (u : orbitImage y) := l i u • G.model.ad y (d.signedVector i)
  have hL : CanMove y (fun u => ∑ i, L i u) :=
    CanMove.sum Finset.univ L (fun i => signed_motion rank hr i (l i))
  refine motion_of_move hL ((F.T.dChar a).comp t) (fun u => ?_)
  have hsum : t u + ∑ i, l i u • d.signedVector i = adSection hy u :=
    LinearMap.congr_fun he (adSection hy u)
  calc
    u.val = G.model.ad y (adSection hy u) := (adSection_ad u).symm
    _ = _ := by
      rw [← hsum,map_add,map_sum,G.model.ad_symm y (t u),F.T.tangent_ad
        (show t u ∈ subgroupLie F.T.τ.range from (j u).1.property) h]
      simp only [map_smul,L,LinearMap.comp_apply]


end PhaseTwo.Rep
