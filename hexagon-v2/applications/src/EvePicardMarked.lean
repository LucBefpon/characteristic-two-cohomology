import EvePicardWeight
import SpringerCanonicalOrbit
import PhaseTwo.OrbitFieldStabilizerMatch

/-!
# Prescribed open labels with separately marked paired orbit closures

Use the same subgroup and character isomorphism for all representatives
of the group orbit paired with x. Only an actual open normalizer in that
orbit is asserted to lift to an involution. Every representative of the
Bruhat cell still gives the same label. The two canonical class tests use
one and the same isomorphism to the group of scheme characters.
-/

namespace EvePicard
open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.PhaseTwo.AC (Node)
open _root_.PhaseTwo _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.DerivedCover
open _root_.PhaseTwo.KernelField _root_.PhaseTwo.OrbitFieldStabilizer
open _root_.PhaseTwo.ManuscriptPicard _root_.PhaseTwo.ManuscriptPicard.Labels
open _root_.PhaseTwo.ManuscriptOrbit.Translation (minus)
open SpringerOrbitPicard (FullLines)
open SpringerAffine SpringerDifferentials
open scoped Classical PhaseTwo.ManuscriptPicard.Unipotent SpringerCharacterModel
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 180000

variable {K C : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing C] [Algebra K C] [Algebra.FiniteType K C] {G : AffineGroup K C}

/-- The closure ideal used by the normalization model can be read directly
from an independently chosen group mark. -/
theorem match_iff_ideal (red : G.Reductive) (x : Null G) (t : Invol G) :
    Match red x t ↔ groupIdeal red x = groupIdealAt red t := by
  have h := pair_matches red ((pair_closed red x (expPoint red x)).mpr rfl)
  exact ⟨fun hm => h.symm.trans hm,fun he => h.trans he⟩

/-- Any involution, including the identity, supplies a matched pair. -/
theorem group_mark (red : G.Reductive) (t : Invol G) :
    expPoint red (psiPoint red t) = t ∧ Match red (psiPoint red t) t := by
  have ht := expPoint_psiPoint red t
  exact ⟨ht,pair_matches red ((pair_closed red _ _).mpr ht)⟩

/-- Start with a prescribed ambient flag datum. For each Lie mark the lifted
normalizer, both Weyl actions, the translating subgroup and the character map
are fixed before testing **any** matching group mark or cell representative. -/
theorem prescribed (red : G.Reductive) {H : G.Flag} (d : H.Data) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (_ : Algebra.FiniteType K A)
      (Y : AffineGroup K A) (ρ : Y.Hom (Der G)) (b : Based d ρ)
      (F : Y.Flag) (q : F.Data) (j : H.P →ₗ[ℤ] F.P),
      SchemeCover ρ ∧ FullLines red ρ ∧ Compatible ρ d q j ∧
      (∀ (R : Type) [CommRing R] [Algebra K R],
        (b.T.splitMap.hom R).range = (F.T.splitMap.hom R).range) ∧
      ∀ x : Null G,
        letI := (ManuscriptVolume.normal red x).target
        letI := (group_normalization red x).target
        Match red x (expPoint red x) ∧ Subsingleton (SheafClasses (ManuscriptVolume.S red x)) ∧
        ∃ (w : H.P ≃ₗ[ℤ] H.P) (v : F.P ≃ₗ[ℤ] F.P) (a : Y.Point K)
          (U : Y.SubgroupEquations)
          (ϕ : SheafClasses (orbit_normal red x) ≃* U.scheme.Hom (splitTorus K 1)) (n : ℕ),
          F.Implements a v.toLinearMap ∧ a^2 = 1 ∧ OpenAt F a ∧
          H.Implements ((project ρ).point a) w.toLinearMap ∧ OpenAt H ((project ρ).point a) ∧
          (∀ t : Invol G, Match red x t →
            groupIdeal red x = groupIdealAt red t ∧
            IsConj t.val ((project ρ).point a) ∧ OpenCell H t.val ((project ρ).point a) ∧
            (∀ (y : G.Point K) (w' : H.P ≃ₗ[ℤ] H.P),
              H.Implements y w'.toLinearMap → OpenCell H t.val y → w' = w) ∧
            ∀ y : G.Point K, IsConj t.val y → H.Implements y w.toLinearMap → OpenAt H y →
              ∃ m : Y.Point K, (project ρ).point m = y ∧
                F.Implements m v.toLinearMap ∧ m^2 = 1 ∧ OpenAt F m) ∧
          (∀ μ, j (w μ) = v (j μ)) ∧
          (∀ u : F.P ≃ₗ[ℤ] F.P, (∀ μ, j (w μ) = u (j μ)) → u = v) ∧
          (∀ (R : Type) [CommRing R] [Algebra K R], U.points R = minus ρ F v R) ∧
          ringKrullDim (orbit_normal red x) = ↑n ∧
          (∃! c : SheafClasses (orbit_normal red x), Represents K n c) ∧
          (∃! κ : F.P, (2 : ℤ) • κ = ∑ r ∈ q.roots, r) ∧
          (∀ c : SheafClasses (orbit_normal red x), Represents K n c ↔
            ∀ (R : Type) [CommRing R] [Algebra K R] (z : U.scheme.Point R),
              ∃! t : Node d → Rˣ, b.coroot R t = U.incl.point z ∧
                SpringerCharacterModel.units K R ((ϕ c).point z) = ∏ i, t i) ∧
          ∀ κ : F.P, (2 : ℤ) • κ = (∑ r ∈ q.roots, r) →
            ∀ c : SheafClasses (orbit_normal red x), Represents K n c ↔
              ∀ (R : Type) [CommRing R] [Algebra K R] (z : U.scheme.Point R),
                (SpringerCharacterModel.units K R ((ϕ c).point z) : R) =
                  (U.incl.point z).eval (F.T.charLift κ) := by
  obtain ⟨A,_,_,_,Y,ρ,hρ,_,_,_,hf,_,allFlags⟩ := EvePicard.corollary10_3 red
  obtain ⟨b,F,q,j,ht,h,marks⟩ := (allFlags H).2 d
  refine ⟨A,inferInstance,inferInstance,inferInstance,Y,ρ,b,F,q,j,hρ,hf,h,ht,?_⟩
  intro x
  let := (ManuscriptVolume.normal red x).target
  let := (group_normalization red x).target
  obtain ⟨y,w,hy,ho⟩ := (marks x).1
  obtain ⟨h₀,v,U,ϕ,n,hv,hu,hU,hd,hclass,hroot,canonical⟩ :=
    SpringerOrbitPicard.open_cell red hρ h x hy ho
  obtain ⟨u,he,_,_,⟨a,ha,hi,hao,hc,hp,hpo⟩,lift⟩ :=
    h.toAligned.picard red hρ h.restricts d q x hy ho
  have huv : u = v := hu u he
  subst u
  obtain ⟨κ,hκ⟩ := hroot.exists
  refine ⟨(match_iff_ideal red x _).mpr rfl,h₀,w,v,a,U,ϕ,n,ha,hi,hao,hp,hpo,?_,
    hv,hu,hU,hd,hclass,hroot,fun c =>
      (canonical κ hκ c).trans (coordinate_test red b h hκ ht hU (ϕ c)),canonical⟩
  intro t hm
  have heq := (match_iff_ideal red x t).mp hm
  have hconj := group_conjugate red (expPoint red x) t heq
  have hproj := hconj.symm.trans hc
  have hcell : OpenCell H t.val ((project ρ).point a) := by
    refine ⟨1,H.plus.one_mem,1,H.plus.one_mem,?_⟩
    rw [one_mul,mul_one]
    exact ⟨hproj,hpo⟩
  exact ⟨heq,hproj,hcell,fun _ _ hz he' => open_cell_unique red d hz hp he' hcell,
    fun z hz => lift z (hconj.trans hz)⟩

#check @EvePicard.corollary10_3
#check @EvePicard.prescribed
#print axioms match_iff_ideal
#print axioms group_mark
#print axioms EvePicard.prescribed
end EvePicard
