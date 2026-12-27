import PhaseTwo.ManuscriptLateReduced
import PhaseTwo.DerivedCoverGeometric
import PhaseTwo.DerivedCoverSemisimpleDef

/-! # Theorem 12.6, semisimplicity and the étale cover condition

When the restricted nullcone spans the Lie algebra, the simple coroots
detect characters modulo two. This gives both the vanishing of the integral
kernel and the absence of 2-torsion in the cokernel of restriction.
-/

namespace PhaseTwo.ManuscriptLate
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice CharTwo.PhaseTwo.AC
open CharTwo.Extension.WeylInvolutions
open PhaseTwo.Span PhaseTwo.DerivedCover PhaseTwo.Rep
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data}

theorem even_coordinates (red : G.Reductive) (hs : nullSpan G = ⊤)
    {a : F.P} (ha : EvenWeight d a) (j : Fin F.rank) : Even (a j) := by
  let y : F.Y := Pi.single j 1
  have ht := (F.T.cocharacter_velocity y).choose_spec
  have hv : F.T.cocharacterTangent y ∈ involutionTangent G := by
    rw [whole red,hs]
    exact Submodule.mem_top
  have h := ha.undominated red hv ht.toral
  have he : F.T.dChar a (F.T.cocharacterTangent y) = (Lattice.pair a y : K) := ht.pairing a
  rw [he,CharP.intCast_eq_zero_iff K 2] at h
  have hj : Lattice.pair a y = a j := by simp [Lattice.pair,y,Pi.single_apply]
  simpa only [hj,Nat.cast_ofNat,even_iff_two_dvd] using h

theorem restriction_zero (red : G.Reductive) (hs : nullSpan G = ⊤)
    {a : F.P} (ha : restriction d a = 0) : a = 0 := by
  funext j
  change a j = 0
  generalize hn : (a j).natAbs = n
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    by_cases hz : a j = 0
    · exact hz
    have he : EvenWeight d a := by
      intro i
      change Even (restriction d a i)
      rw [ha]
      exact ⟨0,(zero_add 0).symm⟩
    choose b hb using even_coordinates red hs he
    have heq : a = b + b := funext hb
    have hh : restriction d b = 0 := by
      rw [heq,map_add] at ha
      funext i
      have hi := congrFun ha i
      simp only [Pi.add_apply,Pi.zero_apply] at hi ⊢
      omega
    have hb' := hb j
    have hbj := ih (b j).natAbs (by omega) hh rfl
    omega

theorem profile_onto (red : G.Reductive) (hs : nullSpan G = ⊤) (d : F.Data) :
    Function.Surjective (profile d) := by
  obtain ⟨rank,_⟩ := root_structure K G red F d
  let f : (Node d → ℤ) →ₗ[ℤ] F.Y :=
    { toFun := coSum d
      map_add' := coSum_add
      map_smul' := coSum_smul }
  have hi : Function.Injective f := coSum_injective rank.support
  have hle : Fintype.card (Node d) ≤ F.rank := by
    simpa only [Flag.Y,CharTwo.Lattice,Module.finrank_pi,Fintype.card_fin] using
      LinearMap.finrank_le_finrank_of_injective hi
  let lift : (Fin F.rank → ZMod 2) → F.P := fun u i => (u i).val
  have hj : Function.Injective (profile d ∘ lift) := by
    intro u v e
    have he : EvenWeight d (lift u - lift v) :=
      even_iff.mpr ((map_sub _ _ _).trans (sub_eq_zero.mpr e))
    funext i
    have h := even_coordinates red hs he i
    rw [even_iff_two_dvd,← Nat.cast_ofNat (R := ℤ) (n := 2),
      ← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    simpa only [Pi.sub_apply,lift,Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,
      sub_eq_zero] using h
  have hb : Function.Bijective (profile d ∘ lift) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hj,
      le_antisymm (Fintype.card_le_of_injective _ hj) ?_⟩
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    exact Nat.pow_le_pow_right (by decide) hle
  intro x
  obtain ⟨u,hu⟩ := hb.2 x
  exact ⟨lift u,hu⟩

theorem span_saturated (red : G.Reductive) (hs : nullSpan G = ⊤) (d : F.Data) :
    SimpleSaturated d := by
  intro u y he i
  obtain ⟨a,ha⟩ := profile_onto red hs d (Pi.single i 1)
  have h := congrArg (Lattice.pair a) he
  rw [pair_coSum,pair_smul] at h
  have h' := congrArg (fun n : ℤ => (n : ZMod 2)) h
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_ofNat] at h'
  have hv (j : Node d) : (Lattice.pair a (d.coroot j.val) : ZMod 2) =
      (Pi.single i 1 : Node d → ZMod 2) j := congrFun ha j
  have hz : (u i : ZMod 2) = 0 := by
    simpa [hv,Pi.single_apply,show (2 : ZMod 2) = 0 by decide] using h'
  simpa only [ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_ofNat,even_iff_two_dvd] using hz

theorem span_perfect (red : G.Reductive) (hs : nullSpan G = ⊤) (d : F.Data) :
    _root_.commutator (G.Point K) = ⊤ := by
  obtain ⟨rank,_⟩ := root_structure K G red F d
  apply top_unique
  rw [← Derived.center_generate red]
  refine sup_le le_rfl ?_
  intro x hx
  obtain ⟨t,rfl⟩ := Rep.fixed_maximal red F.maximal (u := x) fun t =>
    (Subgroup.mem_center_iff.mp hx (F.T.τ t)).symm
  obtain ⟨z,hz⟩ := Derived.solve_torus rank.support t (fun a ha => by
    rw [restriction_zero red hs ha,character_zero])
  have h := Derived.sc_mem red d z
  rwa [scTorusMap,MonoidHom.comp_apply,F.T.splitMap_ground,hz] at h

/-- The cover is an actual central isogeny onto the original group. -/
theorem span_cover (red : G.Reductive) (hs : nullSpan G = ⊤) :
    Semisimple G ∧ EtaleCover G := by
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨rank,_⟩ := root_structure K G red F d
  have hp := span_perfect red hs d
  refine ⟨semisimple_of_perfect red hp,?_⟩
  obtain ⟨B,_,_,_,Y,π,hπ,_,he⟩ := DerivedCover.exists_cover red d
  let J := _root_.commutator (G.Point K)
  have hc : EtaleCover (Hull.scheme J) :=
    ⟨B,inferInstance,inferInstance,inferInstance,Y,π,hπ,
      he.mpr ((etale_iff_saturated rank.support).mpr (span_saturated red hs d))⟩
  have hi : Function.Injective (Hull.incl J).pull := by
    intro a b h
    apply G.separating_of_smooth red.smooth
    intro x
    have hx : x ∈ J := by
      dsimp only [J]
      rw [hp]
      exact Subgroup.mem_top _
    exact congrArg (Hull.member J hx).eval h
  obtain ⟨e,_⟩ := tower_iso (Hom.id (Hull.scheme J)) (Hull.incl J) (fun _ _ h => h) hi
    (le_antisymm (fun a _ => Hull.onto J a) (fun a _ => ⟨a,rfl⟩))
  exact hc.iso e

theorem reduced_cover (red : G.Reductive)
    (h : IsReduced (G.Q ⧸ G.polyD.equations) ∨ IsReduced (A ⧸ Inversion.equations G.σ)) :
    Semisimple G ∧ EtaleCover G :=
  span_cover red (h.elim (raw_lie_span G) (raw_group_span red))

end
end PhaseTwo.ManuscriptLate
