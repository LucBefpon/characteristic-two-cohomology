import PhaseTwo.RepTowerQuotient

/-!
# The residual group at the identity label
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Residual _root_.PhaseTwo.Interval
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C E : Type} [Field K] [CommRing A] [CommRing B] [CommRing C] [CommRing E]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K E]
    {G : AffineGroup K A} {Q : AffineGroup K B} {N : AffineGroup K C} {M : AffineGroup K E}
    {r s t : ℕ}
variable [IsAlgClosed K]
    {F : G.Flag} {d : F.Data} {V : Q.Flag} {dQ : V.Data}
    {w v : F.P ≃ₗ[ℤ] F.P} {u : V.P ≃ₗ[ℤ] V.P} {j : V.P →ₗ[ℤ] F.P}
    {n y : G.Point K} {z : Q.Point K}
    {π : F.P →ₗ[ℤ] CharTwo.Lattice s} {hs : Function.Surjective π}
    {τ : F.P →ₗ[ℤ] CharTwo.Lattice r} {hr : Function.Surjective τ}
    {δ : V.P →ₗ[ℤ] CharTwo.Lattice t} {ht : Function.Surjective δ}
local notation "S₁" => subtorus F.T hs
local notation "S₂" => subtorus V.T ht
local notation "S₀" => subtorus F.T hr

omit [IsAlgClosed K] in
theorem identity_torus (h : Anti F v y hr) (hv : ∀ a, v a = a)
    {x : G.Point K} (hx : x ∈ (S₀).τ.range) : x = 1 := by
  obtain ⟨t,rfl⟩ := hx
  rw [subtorus_at,← map_one F.T.τ]
  apply congrArg F.T.τ
  apply character_separates_points
  intro a
  rw [character_pull,(h.kernel _).mpr (hv a),character_zero,character_one]

variable [CharP K 2] [Algebra.FiniteType K A]

theorem residual_identity (red : G.Reductive) (h : Anti F v y hr) (hv : ∀ a, v a = a) :
    ∃ i : (residual S₀).Isomorphism G, i.hom.comp (residualMap S₀) = Hull.incl (transverse S₀) := by
  let J := transverse S₀
  let N := Hull.scheme J
  let ι := Hull.incl J
  let q := residualMap S₀
  have hj : ∀ x : G.Point K, x ∈ J := by
    intro x
    unfold J transverse
    rw [Torus.central_top]
    apply subset_neutral _ (red.connected K) (Set.mem_univ 1) (Set.mem_univ x)
    intro z _
    exact Subgroup.mem_centralizer_iff.mpr (fun t ht => by rw [identity_torus h hv ht,one_mul,mul_one])
  have hi : Function.Injective ι.pull := by
    intro a b he
    apply G.separating_of_smooth red.smooth
    intro x
    exact congrArg (Hull.member J (hj x)).eval he
  apply tower_iso q ι Subtype.val_injective hi
  apply le_antisymm
  · intro a _
    exact Hull.onto J a
  intro a _
  have ha : a ∈ N.rightInvariants (inner S₀).τ.range := by
    rw [invariant_iff (Hull.separating _),inner_range]
    intro z hz x
    have he : z = 1 := by
      apply Hull.point_inj
      rw [map_one]
      exact identity_torus h hv hz
    rw [he,mul_one]
  exact ⟨⟨a,ha⟩,rfl⟩


end PhaseTwo.Rep
