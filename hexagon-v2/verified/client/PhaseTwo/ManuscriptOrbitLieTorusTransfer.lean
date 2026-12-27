import PhaseTwo.ManuscriptOrbitLieMinus
import PhaseTwo.SpanWhole

/-!
# Transporting the toral equations through the moving Levi

The torus charts agree. An ambient fixed character pairs trivially with
all coroots of the moving Levi. Its differential therefore vanishes
on all toral vectors in the linear span of the Levi nullcone.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.LieTranslation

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


open CharTwo.Lattice CharTwo.Geometric CharTwo.Stabilizer
open _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open CharTwo.Extension.WeylInvolutions CharTwo.Symbol CharTwo.Highest

variable {U : Y.SubgroupEquations} {J H : Subgroup (Y.Point K)} {f : Y.Point K}
    {r : ℕ} {T : Y.Torus r} {t : TorusPoints K r}
    {I : Ideal R} {g : Y.Point R} {v : Y.lie}

open CharTwo.Symbol.Jets
open CharTwo.AstraSprint.Levi CharTwo.Extension.Splitting CharTwo.Extension.FaceData
variable {F : Y.Flag} {d : F.Data} {n : Y.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    {FD : D.Flag} {dD : FD.Data} {ι : D.Hom Y} {e : FD.P ≃ₗ[ℤ] F.P}

open CharTwo.Extension.FaceCartan CharTwo.Extension Module
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    [Algebra.FiniteType K B] [Algebra.FiniteType K C]
    {redY : Y.Reductive} {red : G.Reductive} {y : Null Y} {x : Null G}
    {J₀ : Finset F.P}

open CharTwo.PhaseTwo.AC _root_.PhaseTwo.Span

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem map_torus (hm : Matches ι e) {u : D.lie} (hu : u ∈ subgroupLie FD.T.τ.range) :
    ι.tangent u ∈ subgroupLie F.T.τ.range := by
  intro a ha
  rw [Hom.tangent_apply]
  apply hu
  rintro _ ⟨t,rfl⟩
  rw [← Hom.point_eval,hm]
  exact ha _ ⟨_,rfl⟩

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem map_character (hm : Matches ι e) {u : D.lie} (hu : u ∈ subgroupLie FD.T.τ.range)
    (a : F.P) : F.T.dChar a (ι.tangent u) = FD.T.dChar (e.symm a) u := by
  rw [F.T.dChar_apply,Hom.tangent_apply]
  symm
  apply FD.T.dChar_eq hu
  intro t
  rw [← Hom.point_eval,hm,F.T.charLift_eval,character_pull]
  rfl

omit [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem lift_torus (hm : Matches ι e) (hv : v ∈ subgroupLie F.T.τ.range) :
    ∃ u ∈ subgroupLie FD.T.τ.range, ι.tangent u = v := by
  let χ := (F.T.differentialAt v hv).comp e.toAddMonoidHom
  obtain ⟨u,hu,he⟩ := FD.T.realizes_tangent χ
  refine ⟨u,hu,sub_eq_zero.mp ?_⟩
  apply F.T.dChar_detect (Submodule.sub_mem _ (map_torus hm hu) hv)
  intro a
  rw [map_sub,map_character hm hu,he,sub_eq_zero]
  change F.T.dChar (e (e.symm a)) v = F.T.dChar a v
  rw [e.apply_symm_apply]

omit [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem fixed_even (h : RootPosition d ι dD e w) (hn : F.Implements n w.toLinearMap)
    {a : F.P} (ha : w a = a) : EvenWeight dD (e.symm a) := by
  intro i
  have hr := node_root i
  obtain ⟨hb,hw⟩ := (h.positive _).mp hr
  have hp := negative_pair hb hn (by rw [hw,neg_neg]; exact hb) a
  rw [ha,hw,neg_neg,neg_pair] at hp
  rw [← levi_pair h hr,e.apply_symm_apply,show Lattice.pair a (d.coroot (e i.val)) = 0 by omega]
  exact ⟨0,(zero_add _).symm⟩

omit [Algebra.FiniteType K A] [Algebra.FiniteType K C] in
theorem from_levi (redD : D.Reductive) (hι : IsLevi ι)
    (h : RootPosition d ι dD e w) (hn : F.Implements n w.toLinearMap)
    {u : D.lie} (hu : u ∈ nullSpan D) (he : ι.tangent u = v)
    (hk : π.tangent v = 0) (ht : v ∈ subgroupLie F.T.τ.range) :
    v ∈ minus π F w := by
  obtain ⟨z,hz,hz'⟩ := lift_torus h.matches ht
  have hu' : u ∈ subgroupLie FD.T.τ.range := (ι.inj_tangent hι.1 (hz'.trans he.symm)) ▸ hz
  refine ⟨hk,ht,fun a ha => ?_⟩
  rw [← he,map_character h.matches hu']
  exact (fixed_even h hn ha).undominated redD (null_le redD hu) hu'

end PhaseTwo.ManuscriptOrbit.LieTranslation
