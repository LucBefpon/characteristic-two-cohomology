import PhaseTwo.ManuscriptOrbitLieStabilizer
import PhaseTwo.SpanSparse
import PhaseTwo.DerivedCoverCenter

/-!
# Central infinitesimal translations

A central root line would force its coroot tangent to vanish. In
that case the coroot pairing divided by two is integral and defines a
torus tangent pairing to one with the root. This excludes the line in
all characteristics under consideration. The Lie center is therefore
toral, and each of its vectors is fixed by all geometric points.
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

open _root_.PhaseTwo.ManuscriptLate.ConeDescent
open CharTwo.Extension.FaceCartan CharTwo.Extension Module
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    [Algebra.FiniteType K B] [Algebra.FiniteType K C]
    {redY : Y.Reductive} {red : G.Reductive} {y : Null Y} {x : Null G}
    {J₀ : Finset F.P}

open CharTwo.AstraSprint.TheoremD _root_.PhaseTwo.DefectGood
open CharTwo.OrbitOpen

open _root_.PhaseTwo.ManuscriptOrbit.Translation (quotientIncl quotient_iff
  quotientIncl_iff quotientIncl_injective)
open _root_.PhaseTwo.Span

open _root_.PhaseTwo.DerivedCover
variable {a : F.P}

def adCenter (Y : AffineGroup K A) : Submodule K Y.lie where
  carrier := {v | ∀ b, Y.model.ad b v = 0}
  zero_mem' := fun _ => map_zero _
  add_mem' := fun hu hv b => by rw [map_add,hu b,hv b,zero_add]
  smul_mem' := fun _ _ hv b => by rw [map_smul,hv b,smul_zero]

omit [IsAlgClosed K] in
theorem adCenter.stable (Y : AffineGroup K A) : Span.Stable Y (adCenter Y) := by
  intro g v hv b
  obtain ⟨c,hc⟩ := (localAdEquiv g).surjective b
  change localAd g c = b at hc
  rw [← hc,AffineGroup.localAd_ad,hv c,map_zero]

theorem adCenter.inactive (redY : Y.Reductive) (ha : a ∈ d.roots) :
    ¬ Active F (adCenter Y) a := by
  let := redY.domain
  obtain ⟨rank,hd⟩ := root_structure K Y redY F d
  let r := (rank.rootGroups hd).root a ha
  intro h
  have hv := h.mem redY d ((d.positive _).mp ha).1 r.plus.vector_weight
  have hc := hv r.minus.vector
  rw [r.coroot_bracket ha] at hc
  have he (b : F.P) : 2 ∣ Lattice.pair b (d.coroot a) := by
    have hp := r.coroot_pair b
    rw [hc,map_zero,eq_comm,CharP.intCast_eq_zero_iff K 2] at hp
    simpa only [Nat.cast_ofNat] using hp
  let χ : F.P →+ K :=
    { toFun := fun b => ((Lattice.pair b (d.coroot a) / 2 : ℤ) : K)
      map_zero' := by rw [zero_pair]; simp
      map_add' := fun b c => by
        have := he b
        rw [add_pair,← Int.cast_add]
        exact congrArg (Int.cast (R := K)) (by omega) }
  obtain ⟨u,hu,hu'⟩ := F.T.realizes_tangent χ
  have he' : χ a = 1 := by
    change ((Lattice.pair a (d.coroot a) / 2 : ℤ) : K) = 1
    rw [(d.reflection a ha).1,show (2 : ℤ)/2 = 1 by decide,Int.cast_one]
  have hn := hv u
  rw [F.T.tangent_ad hu r.plus.vector_weight,hu',he',one_smul] at hn
  exact (rank.spaces hd).plus_nonzero ha hn

theorem adCenter.toral (redY : Y.Reductive) (d : F.Data) (hv : v ∈ adCenter Y) :
    v ∈ subgroupLie F.T.τ.range := by
  let := redY.domain
  obtain ⟨rank,_⟩ := root_structure K Y redY F d
  rw [← d.adSplit.sum_proj v]
  apply Submodule.sum_mem
  intro a _
  have hw := d.weightProj_weight a v
  by_cases h : a = 0
  · subst a
    exact rank.central _ hw
  by_cases hz : d.weightProj a v = 0
  · exact hz.symm ▸ Submodule.zero_mem _
  have hm : d.weightProj a v ∈ adCenter Y :=
    d.adSplit.proj_mem (S := adCenter Y) (fun g _ _ hk => stable Y g hk) hv _
  have hn : Active F (adCenter Y) a := ⟨_,hm,hz,hw⟩
  exfalso
  rcases rank.support _ h _ hz hw with ha|ha
  · exact inactive redY ha hn
  exact inactive redY ha ((Active.neg_iff (stable Y) ha).mp (by rwa [neg_neg]))

theorem adCenter.fixed (redY : Y.Reductive) (d : F.Data) (hv : v ∈ adCenter Y)
    (g : Y.Point K) : localAd g v = v := by
  have ht := toral redY d hv
  have he (a : F.P) (ha : a ∈ d.roots) : F.T.dChar a v = 0 :=
    (stable Y).missing redY ha (inactive redY ha) hv ht
  apply Span.torus_fixed (d := d) redY ht _ g
  intro a ha
  rcases (d.mem_signedRoots a).mp ha with hp|hn
  · exact he a hp
  have h := he (-a) hn
  rwa [F.T.dChar_neg ht,neg_eq_zero] at h

theorem adCenter.central (redY : Y.Reductive) (d : F.Data) (hv : v ∈ adCenter Y) :
    step v ∈ SchemeCenter.points Y (Trunc K 2) := by
  have sep := Y.separating_of_smooth redY.smooth
  apply (center_iff_geometric sep _).mp
  apply central_of_base sep
  intro g
  apply mul_inv_eq_iff_eq_mul.mp
  rw [← step_ad,fixed redY d hv]

omit [IsAlgClosed K] [Algebra.FiniteType K C] in
theorem adCenter.kernel (hπ : CentralIsogeny π) (hv : π.tangent v = 0) :
    v ∈ adCenter Y := by
  intro b
  apply Subtype.ext
  rw [Y.model_ad,hπ.tangent_ker_comm hv]
  apply AffineGroup.Dual.ext
  exact fun _ => CharTwo.add_self_eq_zero _

end PhaseTwo.ManuscriptOrbit.LieTranslation
