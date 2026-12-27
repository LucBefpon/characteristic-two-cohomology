import PhaseTwo.ManuscriptOrbitCommon

/-!
# Reduced intersections of orbit closures

The interior weight of the intersection face survives at a common
orbit. Thus that orbit has exactly the intersection face. The order
criterion makes it the largest orbit closure in the intersection.
The two radical equalities below take place in the original coordinate
rings of the two loci.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.Extension.OrbitGeometry CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open PhaseTwo.Orbit PhaseTwo.Rep PhaseTwo.Normalize
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {K A B : Type} [Field K] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A}

theorem orbit_radical [Algebra.FiniteType K B] (X : G.AlgebraAction B)
    {ι : Type} (L : ι → Ideal B)
    (hp : ∀ p : B →ₐ[K] K, ∃ x, L x = orbitKernel X p)
    (hs : ∀ x, ∀ g : G.Point K, ∀ a ∈ L x, X.act g a ∈ L x)
    {x y z : ι} (hr : (L z).IsPrime)
    (hx : L x ≤ L z) (hy : L y ≤ L z)
    (hm : ∀ t, L x ≤ L t → L y ≤ L t → L z ≤ L t) :
    L z = (L x ⊔ L y).radical := by
  refine le_antisymm ?_ ((Ideal.radical_mono (sup_le hx hy)).trans hr.isRadical.radical.le)
  intro a ha
  apply (Vertex.vanishes_iff_radical K _ _).mp
  intro p h
  obtain ⟨t,ht⟩ := hp p
  have hb (s : ι) (hs' : L s ≤ L x ⊔ L y) : L s ≤ L t := by
    rw [ht]
    intro b hmem
    exact (orbitKernel_mem X p b).mpr (fun g => h (hs' (hs s g b hmem)))
  have he := hm t (hb x le_sup_left) (hb y le_sup_right) ha
  rw [ht] at he
  exact orbitKernel_le X p he

universe v
variable [CharP K 2] [Algebra.FiniteType K A]
    {F : G.Flag} {d : F.Data} (red : G.Reductive) {x y z : Null G}

theorem paired_radical (hx : coneIdeal x ≤ coneIdeal z) (hy : coneIdeal y ≤ coneIdeal z)
    (hm : ∀ t : Null G, coneIdeal x ≤ coneIdeal t → coneIdeal y ≤ coneIdeal t →
      coneIdeal z ≤ coneIdeal t) :
    coneIdeal z = (coneIdeal x ⊔ coneIdeal y).radical ∧
      groupIdeal red z = (groupIdeal red x ⊔ groupIdeal red y).radical := by
  let : Algebra.FiniteType K G.Cone :=
    Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  constructor
  · apply orbit_radical _ coneIdeal (cone_kernel_rep red) _ (coneIdeal_prime red z) hx hy hm
    intro t
    rw [cone_kernel red t]
    exact fun g _ ha => orbitKernel_stable _ _ g ha
  refine orbit_radical _ (groupIdeal red) (group_kernel_rep red) ?_ (groupIdeal_prime red z)
    ((inclusion_iff red x z).mp hx) ((inclusion_iff red y z).mp hy) ?_
  · intro t
    rw [ideal_is_kernel red t]
    exact fun g _ ha => orbitKernel_stable _ _ g ha
  intro t ht ht'
  exact (inclusion_iff red z t).mp
    (hm t ((inclusion_iff red x t).mpr ht) ((inclusion_iff red y t).mpr ht'))

theorem intersection_face {J L : Finset F.P}
    (hj : OppositionStable d J) (hl : OppositionStable d L)
    (hx : FaceConclusion.{v} red d J (lieAct red x) (lieU red x))
    (hy : FaceConclusion.{v} red d L (lieAct red y) (lieU red y)) :
    ∃ z : Null G, coneIdeal z = (coneIdeal x ⊔ coneIdeal y).radical ∧
      groupIdeal red z = (groupIdeal red x ⊔ groupIdeal red y).radical ∧
      FaceConclusion.{v} red d (J ∪ L) (lieAct red z) (lieU red z) ∧
      FaceConclusion.{v} red d (J ∪ L) (groupAction red z) (groupU red z) := by
  obtain ⟨u⟩ := (CharTwo.theoremB K G red F d).cohomology_weights.upper
  obtain ⟨h,hd,e,_⟩ := reductive_root_hypotheses d red
  obtain ⟨hj',he⟩ := face_inter hj hl
  have hδ := deltaFace_mem_face h hd (h.opposes e) hj'
  let i : d.Λ := ⟨deltaFace d (J ∪ L),face_le_Λ d _ hδ.1⟩
  have hi : i.val ∈ FaceData.face d J ⊓ FaceData.face d L := by rw [he]; exact hδ.1
  obtain ⟨z,hxz,hyz,hz⟩ := common_weight red u i x y
    (by rw [lie_weights_orbit,hx.survives u]; exact hi.1)
    (by rw [lie_weights_orbit,hy.survives u]; exact hi.2)
  obtain ⟨M,⟨hm,hz',hz''⟩,_⟩ := paired_face.{v} red d z
  rw [lie_weights_orbit,hz'.survives u] at hz
  have hsub : M ⊆ J ∪ L := by
    intro a ha
    by_contra hn
    have hz₀ : Lattice.pair (deltaFace d (J ∪ L)) (d.coroot a) = 0 := (mem_face.mp hz).2 a ha
    have hp := hδ.2 a (Finset.mem_sdiff.mpr ⟨hm.1 ha,hn⟩)
    omega
  have hface : FaceData.face d M = FaceData.face d (J ∪ L) := by
    refine le_antisymm ?_ (fun _ hb => ⟨hb.1,fun a ha => hb.2 a (hsub ha)⟩)
    rw [← he]
    exact le_inf ((face_order red hx hz').mp hxz) ((face_order red hy hz').mp hyz)
  have hM := face_unique_of_opp h hd (h.opposes e) hm hj' (fun _ => by rw [hface])
  subst M
  have ht : ∀ t : Null G, coneIdeal x ≤ coneIdeal t → coneIdeal y ≤ coneIdeal t →
      coneIdeal z ≤ coneIdeal t := by
    intro t hxt hyt
    obtain ⟨T,⟨_,ht,_⟩,_⟩ := paired_face.{v} red d t
    rw [face_order red hz' ht,← he]
    exact le_inf ((face_order red hx ht).mp hxt) ((face_order red hy ht).mp hyt)
  have hr := paired_radical red hxz hyz ht
  exact ⟨z,hr.1,hr.2,hz',hz''⟩

theorem intersection (u : d.UpperIso (G.cupUntwist red.smooth)) (x y : Null G) :
    ∃ z : Null G, coneIdeal z = (coneIdeal x ⊔ coneIdeal y).radical ∧
      groupIdeal red z = (groupIdeal red x ⊔ groupIdeal red y).radical ∧
      lieWeights red u (coneIdeal z) = lieWeights red u (coneIdeal x) ∩ lieWeights red u (coneIdeal y) ∧
      groupWeights red u (groupIdeal red z) =
        groupWeights red u (groupIdeal red x) ∩ groupWeights red u (groupIdeal red y) := by
  obtain ⟨J,⟨hj,hx,gx⟩,_⟩ := paired_face.{0} red d x
  obtain ⟨L,⟨hl,hy,gy⟩,_⟩ := paired_face.{0} red d y
  obtain ⟨z,h₁,h₂,hz,gz⟩ := intersection_face red hj hl hx hy
  have he := (face_inter hj hl).2
  refine ⟨z,h₁,h₂,?_,?_⟩
  · ext i
    rw [Set.mem_inter_iff,lie_weights_orbit,lie_weights_orbit,lie_weights_orbit,
      hx.survives u,hy.survives u,hz.survives u,← he,AddSubmonoid.mem_inf]
  ext i
  rw [Set.mem_inter_iff,group_weights_orbit,group_weights_orbit,group_weights_orbit,
    gx.survives u,gy.survives u,gz.survives u,← he,AddSubmonoid.mem_inf]

end PhaseTwo.ManuscriptOrbit
