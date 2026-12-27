import PhaseTwo.OrbitPair
import PhaseTwo.RepDetected

/-!
# The orbit posets and the paired restriction maps

Both posets are encoded by their vanishing ideals, ordered by inclusion.
Dualizing both orders gives the usual order by inclusion of closures.
-/
namespace PhaseTwo.Orbit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.ExtensionA204.FaceAndDoubleRees
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

theorem cone_full (red : G.Reductive) (x : Null G) :
    Full (G.coneAction red.smooth) (coneEval x.val x.property) := by
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨g,hg⟩ := Rep.exists_covered red d x
  exact cone_full_of_move red x hg

theorem restriction_and_images (red : G.Reductive) (x : Null G) :
    (G.coneAction red.smooth).lieInvariants.map (quotient x.property) =
      (closureAction red.smooth x.property).lieInvariants ∧
    (G.involutionAction red.smooth).lieInvariants.map (groupRes red x) =
      (groupAction red x).lieInvariants ∧
    Chain (closureAction red.smooth x.property) (atRep x.property) ∧
    Chain (groupAction red x) (groupPoint red x) := by
  have h := cone_full red x
  have k := group_full red x h
  have m := cone_model red.smooth x.property
  have n := group_model red x
  exact ⟨m.lie_restriction red.smooth h,n.lie_restriction red.smooth k,
    m.chain red.smooth h,n.chain red.smooth k⟩

def coneIdeal (x : Null G) : Ideal G.Cone := orbitClosureIdeal G x.val x.property

theorem coneIdeal_mem (red : G.Reductive) (x : Null G) (a : G.Cone) :
    a ∈ coneIdeal x ↔ pull red x a = 0 :=
  (quotient_zero x.property a).symm.trans
    ((cone_model red.smooth x.property).ker (G.separating_of_smooth red.smooth) a)

theorem coneIdeal_prime (red : G.Reductive) (x : Null G) : (coneIdeal x).IsPrime := by
  let := red.domain
  have e : coneIdeal x = RingHom.ker (pull red x).toRingHom := by
    ext f
    exact coneIdeal_mem red x f
  rw [e]
  exact RingHom.ker_isPrime _

theorem eval_pair_mem (red : G.Reductive) (x : Null G) (a : G.FirstExt) :
    G.evalT (splitting red a) ∈ groupIdeal red x ↔ evalExt red a ∈ coneIdeal x := by
  rw [coneIdeal_mem red,evalT_eq_tateEvaluation red]
  change groupPull red x (red.tateEvaluation (splitting red a)).val = 0 ↔ _
  rw [pull_pair,evalExt_apply]

theorem psiIdeal_eq (red : G.Reductive) (x : Null G) :
    psiIdeal red (splitting red) (groupIdeal red x) = coneIdeal x := by
  ext a
  have hp := (groupIdeal_prime red x).isRadical
  obtain ⟨v,hv⟩ := evalExt_sq_mem_range red a
  have he : a^2 ∈ psiIdeal red (splitting red) (groupIdeal red x) ↔ a^2 ∈ coneIdeal x := by
    rw [← hv]
    change v ∈ (psiIdeal red (splitting red) (groupIdeal red x)).comap
      (evalExt red).toRingHom ↔ _
    rw [psiIdeal_comap_evalExt red (splitting red) hp]
    exact eval_pair_mem red x v
  constructor
  · intro ha
    exact (coneIdeal_prime red x).isRadical ⟨2,he.mp (Ideal.pow_mem_of_mem _ ha 2 (by decide))⟩
  intro ha
  exact psiIdeal_isRadical red (splitting red) hp
    ⟨2,he.mpr (Ideal.pow_mem_of_mem _ ha 2 (by decide))⟩

theorem pair_locus (red : G.Reductive) (x : Null G) :
    PrimeSpectrum.zeroLocus (coneIdeal x : Set G.Cone) =
      psiSpec red (splitting red) ''
        PrimeSpectrum.zeroLocus (groupIdeal red x : Set G.Involutions) := by
  rw [← zeroLocus_psiIdeal,psiIdeal_eq]

theorem inclusion_iff (red : G.Reductive) (x y : Null G) :
    coneIdeal x ≤ coneIdeal y ↔ groupIdeal red x ≤ groupIdeal red y := by
  constructor
  · intro h f hf
    obtain ⟨t,ht⟩ := evalT_sq_mem_range red f
    obtain ⟨a,rfl⟩ := (splitting red).surjective t
    apply (groupIdeal_prime red y).isRadical
    refine ⟨2,?_⟩
    rw [← ht,eval_pair_mem]
    apply h
    rw [← eval_pair_mem,ht]
    exact Ideal.pow_mem_of_mem _ hf 2 (by decide)
  intro h
  rw [← psiIdeal_eq red x,← psiIdeal_eq red y]
  exact fun _ ha => h ha

/-- Vanishing ideals of arbitrary geometric involution orbits. -/
def groupClosures (red : G.Reductive) : Set (Ideal G.Involutions) :=
  Set.range (fun y : {g : G.Point K // g^2 = 1} =>
    ideal (G.involutionAction red.smooth) (involutionEval y.val y.property))

theorem group_mem (red : G.Reductive) {I : Ideal G.Involutions} :
    I ∈ groupClosures red ↔ ∃ x : Null G, groupIdeal red x = I := by
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := (expEquiv red).surjective y
    exact ⟨x,rfl⟩
  rintro ⟨x,rfl⟩
  exact ⟨expPoint red x,rfl⟩

def order (red : G.Reductive) :
    groupClosures red ≃o (Set.range (coneIdeal (G := G))) := by
  let f : groupClosures red → Set.range (coneIdeal (G := G)) := fun I =>
    ⟨psiIdeal red (splitting red) I.val,by
      obtain ⟨x,hx⟩ := (group_mem red).mp I.property
      exact ⟨x,by rw [← hx,psiIdeal_eq]⟩⟩
  have rel (I J : groupClosures red) : f I ≤ f J ↔ I ≤ J := by
    obtain ⟨x,hx⟩ := (group_mem red).mp I.property
    obtain ⟨y,hy⟩ := (group_mem red).mp J.property
    change psiIdeal red (splitting red) I.val ≤ psiIdeal red (splitting red) J.val ↔
      I.val ≤ J.val
    rw [← hx,← hy,psiIdeal_eq,psiIdeal_eq,inclusion_iff red]
  refine OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff f rel) ?_
  rintro ⟨_,x,rfl⟩
  exact ⟨⟨groupIdeal red x,(group_mem red).mpr ⟨x,rfl⟩⟩,Subtype.ext (psiIdeal_eq red x)⟩

theorem order_apply (red : G.Reductive) (I : groupClosures red) :
    (order red I).val = psiIdeal red (splitting red) I.val := rfl

theorem stable (red : G.Reductive) (x : Null G) :
    IsDilationStableConeIdeal G (psiIdeal red (splitting red) (groupIdeal red x)) := by
  rw [psiIdeal_eq]
  exact orbitClosureIdeal_dilationStable_of_scaling G x.property (Rep.scalable red x.property)

end
end PhaseTwo.Orbit
