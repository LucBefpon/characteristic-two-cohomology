import PhaseTwo.ACSubdiagram
import PhaseTwo.ManuscriptLatePerpendicularCover

/-! # Theorem 12.6, disjoint components commute

Two dominant one-parameter subgroups test the signs of the coefficients
on a pair of simple roots. Reflection at a disconnected node changes just
one sign. Thus there are no mixed weights in the commutator calculation.
-/
namespace PhaseTwo.ManuscriptLate.Blocks
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.PhaseTwo.AC CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open PhaseTwo.DerivedCover PhaseTwo.Derived PhaseTwo.Rep
open CharTwo.Vertex CharTwo.AstraSprint.Levi
set_option autoImplicit false
set_option maxHeartbeats 990000
variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {L : AffineGroup K B} {M : AffineGroup K C}
    {ι : L.Hom G} {κ : M.Hom G} {F : G.Flag} {J : L.Flag} {d : F.Data} {e : J.Data}
    {i j : Node d}
open CharTwo.Extension.FaceData
variable [IsAlgClosed K]

theorem dual_test (hs : d.RootSupport) (ht : SimpleSaturated d) (hij : i ≠ j) :
    ∃ μ : F.Y, DominantCochar d μ ∧ 0 < Lattice.pair i.val μ ∧ Lattice.pair j.val μ = 0 := by
  obtain ⟨μ,hd,hμ⟩ := select_cocharacter hs ht {j}
  exact ⟨μ,hd,lt_of_le_of_ne (hd _ (node_root i)) (Ne.symm (by simpa [hμ] using hij)),
    (hμ j).mpr (Finset.mem_singleton_self _)⟩

theorem same_sign (hs : d.RootSupport) (ht : SimpleSaturated d) (hij : i ≠ j)
    {m n : ℤ} (h : m • i.val + n • j.val ∈ d.signedRoots) : 0 ≤ m * n := by
  obtain ⟨μ,hd,hp,hz⟩ := dual_test hs ht hij
  obtain ⟨ν,hd',hp',hz'⟩ := dual_test hs ht (Ne.symm hij)
  have he : Lattice.pair (m • i.val + n • j.val) μ = m * Lattice.pair i.val μ := by
    rw [add_pair,smul_pair,smul_pair,hz,mul_zero,add_zero]
  have he' : Lattice.pair (m • i.val + n • j.val) ν = n * Lattice.pair j.val ν := by
    rw [add_pair,smul_pair,smul_pair,hz',mul_zero,zero_add]
  rcases (d.mem_signedRoots _).mp h with h|h
  · exact mul_nonneg (nonneg_of_mul_nonneg_left (he ▸ hd _ h) hp)
      (nonneg_of_mul_nonneg_left (he' ▸ hd' _ h) hp')
  have h₁ := hd _ h
  have h₂ := hd' _ h
  rw [neg_pair,he,← neg_mul] at h₁
  rw [neg_pair,he',← neg_mul] at h₂
  rw [← neg_mul_neg m n]
  exact mul_nonneg (nonneg_of_mul_nonneg_left h₁ hp) (nonneg_of_mul_nonneg_left h₂ hp')

theorem no_mix (hs : d.RootSupport) (ht : SimpleSaturated d) (hij : i ≠ j)
    (hz : cartan d j i = 0) {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    {v : G.lie} (hv : F.T.Weight (m • i.val + n • j.val) v) : v = 0 := by
  obtain ⟨μ,_,hp,he⟩ := dual_test hs ht hij
  have hw : m • i.val + n • j.val ≠ 0 := by
    intro hw
    have h := congrArg (fun a => Lattice.pair a μ) hw
    rw [add_pair,smul_pair,smul_pair,he,mul_zero,add_zero,zero_pair] at h
    exact mul_ne_zero hm hp.ne' h
  by_contra hne
  have h := (d.mem_signedRoots _).mpr (hs _ hw _ hne hv)
  have h' := hs.signed.reflect (node_root i) h
  have hf : d.rootReflection i.val j.val = j.val := by
    change Lattice.pair j.val (d.coroot i.val) = 0 at hz
    rw [reflection_apply,hz,zero_smul,sub_zero]
  rw [map_add,map_smul,map_smul,d.reflection_neg _ (node_root i),hf,smul_neg,← neg_smul] at h'
  have hu := same_sign hs ht hij h
  have hu' := same_sign hs ht hij h'
  rw [neg_mul] at hu'
  exact mul_ne_zero hm hn (by omega)

theorem separated (hs : d.RootSupport) (ht : SimpleSaturated d) (hij : i ≠ j)
    (hz : cartan d j i = 0) {a b : F.P} (ha : a = i.val ∨ a = -i.val)
    (hb : b = j.val ∨ b = -j.val) (p : F.Parameter a) (q : F.Parameter b) (x y : K) :
    Commute (p.u x) (q.u y) := by
  apply p.commutes q _ x y
  intro m n hm hn v hv
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    (try simp only [smul_neg,← neg_smul] at hv) <;>
    exact no_mix hs ht hij hz (by omega) (by omega) hv

end
end PhaseTwo.ManuscriptLate.Blocks
