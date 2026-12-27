import PhaseTwo.ManuscriptPicardLabelAction
import PhaseTwo.ManuscriptLateDerivedRoots

/-!
# Corollary 10.3, the positive roots used in the canonical character

Push a positive root vector through the differential, which is injective
on nonzero weight spaces. A nonzero ambient weight projection is positive
and restricts to the original root. Comparing the root counts gives a
bijection and identifies twice the Weyl vector.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Labels

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.Derived _root_.PhaseTwo.Rep
open _root_.PhaseTwo.Orbit
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 180000

variable {K A C : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing C] [Algebra K C] [Algebra.FiniteType K C]
    {Y : AffineGroup K A} {G : AffineGroup K C} {ρ : Y.Hom (Der G)}
    {F : Y.Flag} {H : G.Flag} {d : H.Data}

open _root_.PhaseTwo.Residual
variable {j : H.P →ₗ[ℤ] F.P}

omit [Algebra.FiniteType K A] in
theorem Aligned.root (h : Aligned ρ F H) (hρ : SchemeCover ρ)
    (hp : Placed H j (project ρ) F.T) (d : H.Data) (q : F.Data)
    {b : F.P} (hb : b ∈ q.roots) :
    ∃ a ∈ d.roots, j a = b := by
  obtain ⟨hb₀,v,hv,hv₀,hb'⟩ := (q.positive _).mp hb
  have hn : (project ρ).tangent v ≠ 0 := by
    intro he
    apply hρ.isogeny.tangent_ne_zero_of_weight hb₀ hv₀ hb'
    apply (derIncl G).inj_tangent (Hull.onto _)
    rw [map_zero]
    exact he
  have hm : (project ρ).tangent v ∈ subgroupLie H.plus := by
    intro a ha
    apply hv
    intro y hy
    exact ha _ (h.upper y hy)
  obtain ⟨a,ha⟩ := d.significant_proj hn
  have he : j a = b := by
    by_contra he
    obtain ⟨t,ht⟩ := Lattice.separate (K := K) he
    have ht' := d.weightProj_weight a ((project ρ).tangent v) (pullPoints K j t)
    rw [← d.weightProj_torus,← hp t,← Hom.adjoint_map,localAd,hb',
      map_smul,map_smul,character_pull] at ht'
    exact ht (Units.ext (smul_left_injective K ha ht'.symm))
  have ha₀ : a ≠ 0 := fun h => hb₀ (by rw [← he,h,map_zero])
  exact ⟨a,(d.positive a).mpr ⟨ha₀,_,d.weightProj_subgroup H.torus_plus hm a,ha,
    d.weightProj_weight _ _⟩,he⟩

theorem count (red : G.Reductive) (hρ : SchemeCover ρ) (d : H.Data) (q : F.Data) :
    d.roots.card = q.roots.card := by
  let rd := derived_reductive red
  obtain ⟨_,_,_,p⟩ := ManuscriptLate.Classical.placement (ι := derIncl G) red d
    (Hull.onto _) (derived_range red)
  obtain ⟨D,e,u,p',hr⟩ := p.chamber red rd
  let J := hρ.isogeny.pushFlag hρ.reductive rd F
  obtain ⟨b⟩ := J.data_exists rd
  obtain ⟨g,⟨c⟩⟩ := Isomorphism.inner_alignment rd D J
  calc
    d.roots.card = e.roots.card := by
      rw [← hr,Finset.card_image_of_injOn]
      exact fun _ ha _ hb => p'.injective red _ ha _ hb
    _ = b.roots.card := c.N e b
    _ = q.roots.card := by
      rw [← hρ.isogeny.roots_image_eq hρ.reductive rd q b,
        Finset.card_image_of_injective _ (hρ.isogeny.characterPull_injective hρ.reductive rd F)]

theorem Aligned.roots (h : Aligned ρ F H) (red : G.Reductive) (hρ : SchemeCover ρ)
    (hp : Placed H j (project ρ) F.T) (d : H.Data) (q : F.Data) :
    d.roots.image j = q.roots ∧ Set.InjOn j (d.roots : Set H.P) ∧
      j (∑ a ∈ d.roots, a) = ∑ b ∈ q.roots, b := by
  have he : q.roots = d.roots.image j := Finset.eq_of_subset_of_card_le
    (fun _ hb => Finset.mem_image.mpr (h.root hρ hp d q hb))
    (Finset.card_image_le.trans (count red hρ d q).le)
  have hi : Set.InjOn j (d.roots : Set H.P) :=
    Finset.card_image_iff.mp (he.symm ▸ (count red hρ d q).symm)
  exact ⟨he.symm,hi,by rw [map_sum,he,Finset.sum_image hi]⟩


end PhaseTwo.ManuscriptPicard.Labels
