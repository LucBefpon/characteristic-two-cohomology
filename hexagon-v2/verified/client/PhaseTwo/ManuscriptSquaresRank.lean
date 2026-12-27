import PhaseTwo.ManuscriptSquaresAll
import CharTwo.DegreeTableA

/-!
# The defect and the parity of an irreducible A chain
-/
namespace PhaseTwo.ManuscriptSquares.Simple
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction CharTwo.PhaseTwo.AC
open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.DegreeTable
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.ManuscriptOrbit.Trace
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 170000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {n : ℕ}

theorem twice_rank (hw : d.InvolutiveLongest) : 2*d.t₀ ≤ F.rank := by
  let f := d.orbitOpp (ZMod 2)
  have hm : LinearMap.range f ≤ LinearMap.ker f := by
    rintro _ ⟨x,rfl⟩
    let a : F.P := fun i => (x i).val
    have ha : x = fun i => (a i : ZMod 2) := by
      funext i
      simp only [a,Int.cast_natCast,ZMod.natCast_zmod_val]
    apply LinearMap.mem_ker.mpr
    unfold f
    rw [ha,d.orbitOpp_cast,d.orbitOpp_cast,map_sub,hw a]
    funext i
    simp only [Pi.sub_apply,Int.cast_sub,Pi.zero_apply]
    exact (show ∀ a b : ZMod 2, a - b - (b - a) = 0 by decide) _ _
  have h := Submodule.finrank_mono hm
  have he := f.finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_fin] at he
  change 2 * Module.finrank (ZMod 2) (LinearMap.range f) ≤ _
  omega

theorem cascade_card (n : ℕ) : (cascadeA n).card = (n+1)/2 := by
  unfold cascadeA
  rw [Finset.card_image_of_injOn,Finset.card_range]
  intro i hi j hj he
  simp only [Finset.mem_coe,Finset.mem_range] at hi hj
  have h₁ := congrFun he ⟨i,by omega⟩
  have h₂ := congrFun he ⟨j,by omega⟩
  dsimp only [rootA] at h₁ h₂
  split_ifs at h₁ h₂ <;> omega

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem rank_A (red : G.Reductive) (ht : HasType d (typeA n)) : d.r = (n+1)/2 := by
  obtain ⟨_,_,e,⟨w⟩⟩ := reductive_root_hypotheses d red
  rw [←e.rank w.involutive,ht.cascade_eq red,
    Finset.card_image_of_injective _ ht.rootMap_injective]
  exact cascade_card n

theorem even_A (hs : Semisimple G) (ht : HasType d (typeA n)) (hf : d.f = 0) :
    Even n := by
  have hi := LinearMap.finrank_le_finrank_of_injective
    (restriction_injective hs.reductive hs.perfect d)
  have hn : F.rank ≤ n := by
    simpa only [Flag.P,CharTwo.Lattice,Module.finrank_pi,Fintype.card_fin,Node,
      ← Fintype.card_congr ht.simpleEquiv] using hi
  obtain ⟨_,_,_,⟨w⟩⟩ := reductive_root_hypotheses d hs.reductive
  have h := twice_rank w.involutive
  rw [Data.f,rank_A hs.reductive ht] at hf
  exact ⟨n/2,by omega⟩

end
end PhaseTwo.ManuscriptSquares.Simple
