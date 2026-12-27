import PhaseTwo.ManuscriptMinusculeFormula
import CharTwo.ExampleSpinPartitions
import CharTwo.DegreeTableBridge

/-!
# Transport between group roots and simple-root coordinates
-/
namespace PhaseTwo.ManuscriptMinuscule
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.Highest CharTwo.Spin
open _root_.PhaseTwo.Manuscript.Parabolic
open scoped Classical Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b μ lam ν : F.P} {x y f : A}

open CharTwo.DegreeTable
variable {n : ℕ} {R : CartanSystem n} {ht : HasType d R} (sc : SimplyConnected ht)
    {w : Fin n → ℤ}

def roots (red : G.Reductive) (ht : HasType d R) : ↥R.posRoots ≃ ↥d.roots :=
  Equiv.ofBijective (fun i => ⟨ht.rootMap i.val,(ht.rootMap_mem_and_coroot red i.property).1⟩)
    ⟨fun _ _ h => Subtype.ext (ht.rootMap_injective (congrArg Subtype.val h)),fun j => by
      obtain ⟨x,hx,he⟩ := (ht.mem_roots_iff red _).mp j.property
      exact ⟨⟨x,hx⟩,Subtype.ext he⟩⟩

theorem coroot (red : G.Reductive) (hw : sc.weightEquiv lam = w)
    {b : Fin n → ℤ} (hb : b ∈ R.posRoots) :
    pair lam (d.coroot (ht.rootMap b)) = wtPair w (R.coroot b) := by
  rw [ht.coroot_eq red hb, ht.pair_any_corootMap,← hw]
  rfl

theorem minuscule (red : G.Reductive) (hw : sc.weightEquiv lam = w)
    (hm : IsSelfDualMinuscule R w) : IsMinuscule d lam := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := (ht.mem_roots_iff red _).mp ha
  rw [coroot sc red hw hb]
  exact hm.minuscule b hb

theorem selfDual (red : G.Reductive) (hw : sc.weightEquiv lam = w)
    (hm : IsSelfDualMinuscule R w) : lam ∈ d.Γ := by
  rw [sc.mem_Γ_iff red,hw]
  exact hm.selfDual

theorem displacement (hp : Pinned p) (hw : sc.weightEquiv lam = w) :
    lam - d.w₀ lam = ht.rootMap (twoLamVec R w) := by
  have he := p.expansion ((cascade p).formulas hp.red).representative
  rw [he lam,ht.cascade_eq hp.red,Finset.sum_image (fun _ _ _ _ h =>
    ht.rootMap_injective h),twoLamVec,map_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [map_smul,coroot sc hp.red hw (R.cascade_valid.subset hb)]

theorem length (red : G.Reductive) (hw : sc.weightEquiv lam = w)
    (hm : IsSelfDualMinuscule R w) : (d.degree lam).toNat = (cascadeSupport R w).card := by
  have he : d.degree lam = ((cascadeSupport R w).card : ℤ) := by
    rw [Data.degree,Data.η,pair_sum,ht.cascade_eq red,
      Finset.sum_image (fun _ _ _ _ h => ht.rootMap_injective h),cascadeSupport,
      ← Finset.sum_boole]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb' := R.cascade_valid.subset hb
    rw [coroot sc red hw hb']
    rcases hm.minuscule _ hb' with h|h <;> simp [h]
  rw [he,Int.toNat_natCast]

end
end PhaseTwo.ManuscriptMinuscule
