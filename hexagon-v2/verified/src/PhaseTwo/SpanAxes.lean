import PhaseTwo.SpanBalance

/-! # Maximal systems of orthogonal short roots -/

namespace PhaseTwo.Span
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.PhaseTwo.AC

open CharTwo.AstraSprint.Orbit PhaseTwo.Orbit CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep
variable {W : Submodule K G.lie} {x : Null G} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
open CharTwo.Extension.OrbitGeometry


variable {B : Block d W}

structure Axes (B : Block d W) where
  basis : Finset F.P
  short : ∀ ⦃a⦄, a ∈ basis → B.short a
  orth : ∀ ⦃a b⦄, a ∈ basis → b ∈ basis → a ≠ b → d.metric a b = 0
  max : ∀ ⦃a⦄, B.short a → ∃ b ∈ basis, d.metric a b ≠ 0

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem exists_axes (B : Block d W) : Nonempty (Axes B) := by
  classical
  let ok := fun S : Finset F.P => (∀ a ∈ S, B.short a) ∧
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → d.metric a b = 0
  let T := d.signedRoots.powerset.filter ok
  have he : T.Nonempty := ⟨∅,by simp [T,ok]⟩
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image T Finset.card he
  obtain ⟨hsub,hS,horth⟩ := Finset.mem_filter.mp hS
  refine ⟨S,fun _ ha => hS _ ha,fun _ _ ha hb => horth _ ha _ hb,?_⟩
  intro a ha
  by_contra! hn
  have hne : a ∉ S := fun h => (signedRoot_metric_pos (B.signed ha.1)).ne' (hn a h)
  have hh : insert a S ∈ T := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset (B.signed ha.1)
      (Finset.mem_powerset.mp hsub)),?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact ha
      exact hS _ hi
    intro i hi j hj hij
    rcases Finset.mem_insert.mp hi with rfl|hi' <;> rcases Finset.mem_insert.mp hj with rfl|hj'
    · exact (hij rfl).elim
    · exact hn _ hj'
    · rw [d.metric_symm]
      exact hn _ hi'
    exact horth _ hi' _ hj' hij
  have h := hmax _ hh
  rw [Finset.card_insert_of_notMem hne] at h
  omega

variable (S : Axes B)

theorem Axes.exists (S : Axes B) : S.basis.Nonempty := by
  obtain ⟨a,ha,h⟩ := B.witness
  obtain ⟨b,hb,_⟩ := S.max (a := a) ⟨.inl ha,h⟩
  exact ⟨b,hb⟩

theorem Axes.pair_zero (ha : a ∈ S.basis) (hb : b ∈ S.basis) (hne : a ≠ b) :
    Lattice.pair a (signedCoroot d b) = 0 := by
  have hr := B.signed (S.short hb).1
  have h := metric_pair_signed B.sign hr a
  rw [S.orth ha hb hne,mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_right (signedRoot_metric_pos hr).ne'

theorem Axes.axis_even (ha : a ∈ S.basis) (hb : b ∈ S.basis) :
    Even (Lattice.pair a (signedCoroot d b)) := by
  by_cases h : a = b
  · rw [h,pair_signedCoroot_self B.sign (B.signed (S.short hb).1)]
    exact ⟨1,rfl⟩
  rw [S.pair_zero ha hb h]
  exact ⟨0,rfl⟩

theorem Axes.parallel (ha : B.short a)
    (he : ∀ b ∈ S.basis, Even (Lattice.pair a (signedCoroot d b))) :
    ∃ b ∈ S.basis, a = b ∨ a = -b := by
  obtain ⟨b,hb,h⟩ := S.max ha
  refine ⟨b,hb,?_⟩
  by_contra! hn
  have hr := B.signed (S.short hb).1
  have hh := same_pair_le B.sign B.rank.2 (B.signed ha.1) hr (B.same_norm ha (S.short hb)) hn.1 hn.2
  obtain ⟨u,hu⟩ := he b hb
  have hk := metric_pair_signed B.sign hr a
  rw [show Lattice.pair a (signedCoroot d b) = 0 by omega,zero_mul] at hk
  omega

theorem Axes.permute (ha : a ∈ S.basis) (hb : B.long b) :
    ∃ c ∈ S.basis, signedReflection d b a = c ∨ signedReflection d b a = -c := by
  apply S.parallel (B.reflect_short (B.signed hb.1) (S.short ha))
  intro c hc
  rw [signedReflection_apply,sub_pair,smul_pair,B.mixed_pair (S.short hc) hb]
  exact (S.axis_even ha hc).sub ((even_two_mul _).mul_left _)

end
end PhaseTwo.Span
