import PhaseTwo.ManuscriptTableGBrackets

/-!
# The G₂ column of face generators

Compute the surviving weight monoids as additive monoids in the
actual character lattice, including the fundamental-weight indices.
-/

noncomputable section
namespace PhaseTwo.ManuscriptTable.GTwo

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open CharTwo.Extension.WeylInvolutions CharTwo.Local.Jet CharTwo.Symbol.Jets
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart Module

set_option autoImplicit false
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 50000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {n : G.Point K}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}

open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Span
open CharTwo.DegreeTable CharTwo.G2SL4
open _root_.PhaseTwo.ManuscriptOrbit

variable (ht : HasType d typeG2)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem omega_short (sc : SimplyConnected ht) : sc.omega 0 = rt ht 2 1 := by
  apply sc.weightEquiv.injective
  funext i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · rw [sc.weightEquiv_apply,sc.pair_omega,sc.weightEquiv_apply,HasType.simpleCoroot,
      pair₀]
    decide
  rw [sc.weightEquiv_apply,sc.pair_omega,sc.weightEquiv_apply,HasType.simpleCoroot,pair₁]
  decide

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem omega_long (sc : SimplyConnected ht) : sc.omega 1 = rt ht 3 2 := by
  apply sc.weightEquiv.injective
  funext i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · rw [sc.weightEquiv_apply,sc.pair_omega,sc.weightEquiv_apply,HasType.simpleCoroot,
      pair₀]
    decide
  rw [sc.weightEquiv_apply,sc.pair_omega,sc.weightEquiv_apply,HasType.simpleCoroot,pair₁]
  decide

theorem omega_mem (red : G.Reductive) (sc : SimplyConnected ht) (i : Fin 2) :
    sc.omega i ∈ d.Λ := by
  refine (d.mem_Λ _).mpr ⟨by rw [negative ht red sc,neg_neg],(sc.dominant_iff red _).mpr ?_⟩
  intro j
  rw [sc.weightEquiv_apply,sc.pair_omega]
  split <;> decide

theorem decompose (red : G.Reductive) (sc : SimplyConnected ht) {x : F.P} (hx : x ∈ d.Λ) :
    ∃ i j : ℕ, x = i • sc.omega 0 + j • sc.omega 1 := by
  have h := (sc.dominant_iff red x).mp ((d.mem_Λ _).mp hx).2
  refine ⟨(sc.weightEquiv x 0).toNat,(sc.weightEquiv x 1).toNat,?_⟩
  rw [← natCast_zsmul,← natCast_zsmul,Int.toNat_of_nonneg (h 0),Int.toNat_of_nonneg (h 1)]
  exact (sc.weightEquiv.symm_apply_apply x).symm.trans (by
    rw [sc.weightEquiv_symm_apply,Fin.sum_univ_two])

theorem face_all (red : G.Reductive) (sc : SimplyConnected ht) :
    FaceData.face d ∅ = AddSubmonoid.closure ({sc.omega 0,sc.omega 1} : Set F.P) := by
  rw [(reductive_face_empty d red).1]
  refine le_antisymm ?_ (AddSubmonoid.closure_le.mpr ?_)
  · intro x hx
    obtain ⟨i,j,rfl⟩ := decompose ht red sc hx
    exact add_mem (nsmul_mem (AddSubmonoid.subset_closure (Set.mem_insert _ _)) _)
      (nsmul_mem (AddSubmonoid.subset_closure (Set.mem_insert_of_mem _ rfl)) _)
  rintro x (rfl|hx)
  · exact omega_mem ht red sc 0
  rw [Set.mem_singleton_iff.mp hx]
  exact omega_mem ht red sc 1

theorem face_long (red : G.Reductive) (sc : SimplyConnected ht) :
    FaceData.face d {ht.simple 0} = AddSubmonoid.closure ({sc.omega 1} : Set F.P) := by
  refine le_antisymm ?_ (AddSubmonoid.closure_le.mpr ?_)
  · intro x hx
    obtain ⟨i,j,rfl⟩ := decompose ht red sc hx.1
    have h := hx.2 _ (Finset.mem_singleton_self _)
    have h₀ : Lattice.pair (sc.omega 0) (d.coroot (ht.simple 0)) = 1 := sc.pair_omega 0 0
    have h₁ : Lattice.pair (sc.omega 1) (d.coroot (ht.simple 0)) = 0 := sc.pair_omega 1 0
    rw [add_pair,← natCast_zsmul,← natCast_zsmul,smul_pair,smul_pair,h₀,h₁] at h
    rw [show i = 0 by omega,zero_smul,zero_add]
    exact nsmul_mem (AddSubmonoid.subset_closure rfl) _
  intro x hx
  rw [Set.mem_singleton_iff.mp hx]
  refine ⟨omega_mem ht red sc 1,?_⟩
  intro a ha
  rw [Finset.mem_singleton.mp ha]
  exact sc.pair_omega 1 0

end PhaseTwo.ManuscriptTable.GTwo
