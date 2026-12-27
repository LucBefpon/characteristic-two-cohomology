import PhaseTwo.ManuscriptPicardCoroot
import PhaseTwo.ManuscriptNormalWeights
import PhaseTwo.ManuscriptOrbitModelsChamber
import PhaseTwo.RepAuxiliary

/-!
# The image of one minus the involution on the simply connected lattice

Choose a chamber making the roots negated by the involution a standard Levi.
On the corresponding simple coroots an integral half of the given restriction
extends to a weight by simple connectedness. The remaining error is both
fixed and negated. We prove fixedness by simple descents in that Levi.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open Polynomial
open scoped Classical Polynomial nonZeroDivisors

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K R L : Type} [Field K] [CommRing R] [Algebra K R]
    [Field L] [Algebra R L] [IsFractionRing R L]

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity
open CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Cartier
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Extension.Splitting
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.DefectGood

variable {A : Type} [IsAlgClosed K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {red : G.Reductive} {x : Null G}

set_option synthInstance.maxHeartbeats 180000

open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.ManuscriptOrbit.Models
open CharTwo.PhaseTwo.AC CharTwo.ExtensionA204.IntegrationDischarge

theorem adapt (red : G.Reductive) (d : F.Data) (hi : w.symm = w) :
    ∃ (P N : Subgroup (G.Point K)) (hP : G.Borel P) (hN : G.Borel N)
      (he : P ⊓ N = F.T.τ.range) (b : (chamber F hP hN he).Data) (μ : F.Y),
      DominantCochar b μ ∧ Preserves w μ ∧ OppositeOn b μ w := by
  obtain ⟨μ,hw,ho⟩ := fixed_direction d hi
  let U := insert 0 d.signedRoots
  obtain ⟨θ,hθ,hlt⟩ := refine_order μ U
  have h₀ : (0 : F.P) ∈ U := Finset.mem_insert_self _ _
  have hr : F.T.RegularLine θ := by
    intro a ha v hv hw' he
    exact ha (hθ (Finset.mem_insert_of_mem ((d.signed_roots red a).mpr ⟨ha,v,hv,hw'⟩))
      h₀ (he.trans (zero_pair θ).symm))
  obtain ⟨P,N,hP,hN,hPN,hpos⟩ := inherited_chamber red F.T F.maximal hr
  let J := chamber F hP hN hPN
  obtain ⟨b⟩ := J.data_exists red
  have hsub (a : F.P) (ha : a ∈ b.signedRoots) : a ∈ d.signedRoots :=
    (d.signed_roots red a).mpr ((b.signed_roots red a).mp ha)
  refine ⟨P,N,hP,hN,hPN,b,μ,?_,hw,fun a ha => ho a (hsub a ha)⟩
  intro a ha
  obtain ⟨hi,v,hv,hne,hv'⟩ := (b.positive _).mp ha
  have h := hpos _ hi _ hv hne hv'
  by_contra! hneg
  have h' := hlt a (Finset.mem_insert_of_mem (hsub a ((b.mem_signedRoots a).mpr (.inl ha))))
    _ h₀ (by rw [zero_pair]; exact hneg)
  rw [zero_pair] at h'
  exact (not_lt_of_ge h.le) h'

theorem orthogonal_fixed (red : G.Reductive) {μ : F.Y} (hd : DominantCochar d μ)
    (hn : F.Implements n w.toLinearMap) (hw : Preserves w μ) (z : F.P)
    (hz : ∀ a ∈ simpleRoots d.roots, Lattice.pair a μ = 0 → Lattice.pair z (d.coroot a) = 0) :
    w z = z := by
  let := red.domain
  obtain ⟨rank,hd'⟩ := root_structure K G red F d
  let P : G.Point K → Prop := fun m =>
    ∃ v : F.P ≃ₗ[ℤ] F.P, F.Implements m v.toLinearMap ∧ Preserves v μ ∧ v z = w z
  obtain ⟨m,⟨u,hu,hu',hu''⟩,v,hm,hmax⟩ := minimum_realized F P
    (fun t => -d.height (t d.rootSum)) ⟨n,⟨w,hn,hw,rfl⟩,w,hn⟩
  have he : u = v := LinearEquiv.ext fun i => DFunLike.congr_fun (hu.unique hm) i
  subst u
  have hpos : ∀ a ∈ simpleRoots d.roots, v a ∈ d.roots := by
    intro a ha
    have ha' := (mem_simpleRoots.mp ha).1
    rcases moved_root rank.support ha' hm with h|h
    · exact h
    have hzero := descent_perpendicular hd hu' ha' h
    let r := (rank.rootGroups hd').root a ha'
    let s := reflEquiv d a ha'
    have hmr : F.Implements (m * r.n) (s.trans v).toLinearMap := hm.mul r.implements
    have hp' : P (m * r.n) := by
      refine ⟨s.trans v,hmr,fun i => (hu' (s i)).trans (reflection_preserves ha' hzero i),?_⟩
      change v (reflEquiv d a ha' z) = _
      rw [refl_apply,hz a ha hzero,zero_smul,sub_zero,hu'']
    have hle := neg_le_neg_iff.mp (hmax _ hp' _ hmr)
    exact ((right_increases rank.support ha' h).not_ge hle).elim
  exact hu''.symm.trans (preserves_pos_id red d hm (positives_of_simple rank.support hm hpos) z)

theorem even_lift (hs : Semisimple G) (hc : SimplyConnected G) {μ : F.Y}
    (hd : DominantCochar d μ) (hw : Preserves w μ) (ho : OppositeOn d μ w)
    (hn : F.Implements n w.toLinearMap) (hi : w.symm = w) (i : F.P) (he : w i = -i)
    (hp : ∀ a ∈ d.roots, w a = -a → Even (Lattice.pair i (d.coroot a))) :
    ∃ b, i = b - w b := by
  obtain ⟨b,hb⟩ := (ManuscriptNormal.coordinates hs hc d).surjective
    (fun a => Lattice.pair i (d.coroot a.val) / 2)
  let z := i - (b - w b)
  have hf : w z = z := by
    apply orthogonal_fixed hs.reductive hd hn hw
    intro a ha hzero
    have ha' := (mem_simpleRoots.mp ha).1
    have hneg := ho a ((d.mem_signedRoots _).mpr (.inl ha')) hzero
    have hb' : Lattice.pair b (d.coroot a) = Lattice.pair i (d.coroot a) / 2 :=
      congrFun hb ⟨a,ha⟩
    have hwb := negative_pair ha' hn (by rw [hneg,neg_neg]; exact ha') b
    rw [hneg,neg_neg,neg_pair] at hwb
    obtain ⟨t,ht⟩ := hp a ha' hneg
    dsimp only [z]
    rw [sub_pair,sub_pair]
    omega
  have hsq := w.symm_apply_apply b
  rw [hi] at hsq
  have hneg : w z = -z := by
    dsimp only [z]
    rw [map_sub,map_sub,he,hsq,← neg_sub b,neg_sub_neg]
    abel
  have hz : z = 0 := by
    ext j
    have h : -(z j) = z j := congrFun (hneg.symm.trans hf) j
    change z j = 0
    omega
  exact ⟨b,sub_eq_zero.mp hz⟩

end PhaseTwo.ManuscriptPicard
