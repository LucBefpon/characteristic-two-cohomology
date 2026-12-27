import PhaseTwo.ManuscriptLateMixedFactor

/-! # Corollary 12.5, all products of the simply connected source types -/
namespace PhaseTwo.ManuscriptLate.Mixed
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.AstraSprint.Lines
open PhaseTwo.DerivedCover PhaseTwo.Rep
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
variable {K A B R S C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {H : AffineGroup K B} {L : AffineGroup K C}
    {f : R →ₐ[K] A} {g : S →ₐ[K] B}

open CharTwo.DegreeTable CharTwo.PhaseTwo.AC CharTwo.Extension.FaceData
open Diagram
variable {F : G.Flag} {d : F.Data} {J : H.Flag} {e : J.Data}
    {n : ℕ} {T : CartanSystem n} {ι : H.Hom G} {P : Finset (Node d)}
attribute [local instance] tensor_finiteType
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem induction (m : ℕ) : Source K m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro A _ _ _ G F d hs hc hd hc'
    obtain ⟨rank,hr⟩ := root_structure K G hs.reductive F d
    by_cases h : TypeAC d
    · exact ⟨(Classical.source hs hc h).1,source_AC hs hc h⟩
    have hn := mt (rowBound_iff_typeAC rank.support).mp h
    cases Diagram.excluded rank.support hr hn with
    | B hn c =>
      apply peel hs hc hd hc' ih (by omega) c
      intro B _ _ _ H P e hH hC ht
      obtain ⟨u⟩ := Orthogonal.vectors_B hH hC hn ht
      exact ⟨u.source.1,source_BD u⟩
    | D hn c =>
      apply peel hs hc hd hc' ih (by omega) c
      intro B _ _ _ H P e hH hC ht
      obtain ⟨u⟩ := Orthogonal.vectors_D hH hC hn ht
      exact ⟨u.source.1,source_BD u⟩
    | G2 c =>
      apply peel hs hc hd hc' ih (by decide) c
      intro B _ _ _ H P e hH hC ht
      exact ⟨(Classical.semisimple_G2 hH ht).1,source_G2 hH ht⟩
    | E6 c => exact (hd.E6.false c).elim
    | E7 c => exact (hd.E7.false c).elim
    | E8 c => exact (hd.E8.false c).elim
    | F4 c => exact (hd.F4.false c).elim

theorem source (hs : Semisimple G) (hc : DerivedCover.SimplyConnected G) (hd : NoEF d) :
    IsIntegrallyClosed G.Cone ∧ Gorenstein G.Cone := by
  obtain ⟨hn,hg⟩ := induction _ d hs hc hd le_rfl
  exact ⟨hn,hg.gor⟩

theorem independent {J : G.Flag} (red : G.Reductive) (hd : NoEF d) (b : J.Data) : NoEF b := by
  obtain ⟨g,⟨c⟩⟩ := AffineGroup.Isomorphism.inner_alignment red F J
  exact (Part.of_equiv (DRefine.nodes c d b) (fun i j => (DRefine.entries c d b i j).symm)).noEF hd

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem transport (u : Node d ≃ Node e) (h : ∀ i j, cartan d i j = cartan e (u i) (u j))
    (hd : NoEF d) : NoEF e := by
  apply Part.noEF _ hd
  exact Part.of_equiv u.symm (fun i j => (by rw [h,u.apply_symm_apply,u.apply_symm_apply]))

theorem semisimple (hs : Semisimple G) (hd : NoEF d) :
    IsIntegrallyClosed G.Cone ∧ Gorenstein G.Cone := by
  obtain ⟨B,_,_,_,L,π,hπ⟩ := hs.exists_geometric
  have rh := hπ.reductive
  have red := hs.reductive
  have hL := (semisimple_isogeny_iff red rh hπ.isogeny).mpr hs
  obtain ⟨J⟩ := flag_existence K L rh
  obtain ⟨e⟩ := J.data_exists rh
  have hp := hπ.isogeny
  obtain ⟨b⟩ := (hp.pushFlag rh red J).data_exists red
  have hi := hp.characterPull_injective rh red J
  obtain ⟨u,hu⟩ := Classical.cartan_transport (d := b) (e := e)
    (hp.characterPull rh red J) (hp.roots_image_eq rh red e b)
    (fun _ _ _ _ h => hi h) (fun _ _ _ _ _ _ h => hi (by rw [map_add,h]))
    (fun a _ hb => hp.pair_push rh red e b hb (hp.root_pull rh red e b hb) a)
  exact ConeDescent.through_cover hL hπ.simply red hp
    (source hL hπ.simply (transport u hu (independent red hd b)))

end
end PhaseTwo.ManuscriptLate.Mixed
