import PhaseTwo.LoopCentral

/-!
# Making a prescribed Levi chamber standard in the ambient group

Perturb the cocharacter defining the Levi by the Levi's own strictly
dominant cocharacter. It distinguishes the roots on the wall without
disturbing any strict sign away from the wall.
-/
namespace PhaseTwo.Loop
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Splitting CharTwo.PhaseTwo.AC
open CharTwo.AstraSprint.Levi CharTwo.ExtensionA204.IntegrationDischarge
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A : Type} [Field K] [IsAlgClosed K]
    [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data}

variable {B : Type} [CommRing B] [Algebra K B] {L : AffineGroup K B}
    {FL : L.Flag} {dL : FL.Data} {ι : L.Hom G} {e : FL.P ≃ₗ[ℤ] F.P} {μ : F.Y}

open PhaseTwo.Rep

omit [IsAlgClosed K] in
theorem perturb {r : ℕ} (S : Finset (CharTwo.Lattice r)) (μ ν : CharTwo.Lattice r) :
    ∃ θ : CharTwo.Lattice r, ∀ a ∈ S,
      (0 < Lattice.pair a μ → 0 < Lattice.pair a θ) ∧
      (Lattice.pair a μ < 0 → Lattice.pair a θ < 0) ∧
      (Lattice.pair a μ = 0 → Lattice.pair a θ = Lattice.pair a ν) := by
  let M := ∑ a ∈ S, |Lattice.pair a ν|
  let k : ℤ := M + 1
  refine ⟨k • μ + ν,fun a ha => ?_⟩
  have hb : |Lattice.pair a ν| ≤ M :=
    Finset.single_le_sum (f := fun a => |Lattice.pair a ν|) (fun _ _ => abs_nonneg _) ha
  obtain ⟨h₁,h₂⟩ := abs_le.mp hb
  have hk : 0 ≤ k := by unfold k; omega
  have he : Lattice.pair a (k • μ) = k * Lattice.pair a μ := by
    simp only [Lattice.pair,Pi.smul_apply,zsmul_eq_mul,Int.cast_id,Finset.mul_sum,mul_left_comm]
  rw [pair_add,he]
  refine ⟨fun hp => ?_,fun hn => ?_,fun he => by rw [he,mul_zero,zero_add]⟩
  · have h := mul_le_mul_of_nonneg_left (show 1 ≤ Lattice.pair a μ by omega) hk
    rw [mul_one] at h
    unfold k at *
    omega
  have h := mul_le_mul_of_nonneg_left (show Lattice.pair a μ ≤ -1 by omega) hk
  rw [mul_neg_one] at h
  unfold k at *
  omega

variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

theorem standard_line (red : G.Reductive) (redL : L.Reductive)
    (d : F.Data) (dL : FL.Data)
    (hz : ∀ a, a ∈ dL.signedRoots ↔ e a ∈ d.signedRoots ∧ Lattice.pair (e a) μ = 0) :
    ∃ θ : F.Y, F.T.RegularLine θ ∧
      (∀ a ∈ d.signedRoots, 0 < Lattice.pair a θ → 0 ≤ Lattice.pair a μ) ∧
      ∀ a ∈ dL.signedRoots, Lattice.pair (e a) θ = dL.height a := by
  let ν := dualMap e.symm.toLinearMap dL.twiceRho
  obtain ⟨θ,hθ⟩ := perturb d.signedRoots μ ν
  have he (a) (ha : a ∈ dL.signedRoots) : Lattice.pair (e a) θ = dL.height a := by
    obtain ⟨hs,hμ⟩ := (hz a).mp ha
    rw [(hθ _ hs).2.2 hμ,show ν = _ from rfl,dual_pair,LinearEquiv.coe_coe,e.symm_apply_apply]
    rfl
  refine ⟨θ,?_,fun a ha hp => le_of_not_gt fun hn =>
    hp.not_ge ((hθ _ ha).2.1 hn).le,he⟩
  intro i hi v hv hw
  have hs := (d.signed_roots red _).mpr ⟨hi,v,hv,hw⟩
  rcases lt_trichotomy 0 (Lattice.pair i μ) with h|h|h
  · exact ((hθ _ hs).1 h).ne'
  · have ha : e.symm i ∈ dL.signedRoots := by
      rw [hz,e.apply_symm_apply]
      exact ⟨hs,h.symm⟩
    have hval := he _ ha
    rw [e.apply_symm_apply] at hval
    rw [hval]
    obtain ⟨rank,_⟩ := root_structure K L redL FL dL
    rcases (dL.mem_signedRoots _).mp ha with hp|hn
    · exact (rank.support.positive _ hp).ne'
    have h' := rank.support.positive _ hn
    rw [height,neg_pair] at h'
    rw [height]
    omega
  exact ((hθ _ hs).2.1 h).ne

theorem standard_face (red : G.Reductive) (redL : L.Reductive)
    (hι : IsLevi ι) (dL : FL.Data) :
    ∃ (F : G.Flag) (d : F.Data) (e : FL.P ≃ₗ[ℤ] F.P) (μ : F.Y),
      LeviFace d ι dL e μ := by
  obtain ⟨F,e,he⟩ := common_torus redL red ι hι FL
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨μ,hμ⟩ := signed_face red redL d dL he hι
  obtain ⟨θ,hr,hd,hθ⟩ := standard_line red redL d dL hμ
  obtain ⟨P,N,hP,hN,hPN,hpos⟩ := inherited_chamber red F.T F.maximal hr
  let J : G.Flag := ⟨F.rank,F.T,F.maximal,P,N,hP,hN,hPN⟩
  obtain ⟨b⟩ := J.data_exists red
  have hs (a : F.P) : a ∈ b.signedRoots ↔ a ∈ d.signedRoots := by
    rw [b.signed_roots red,d.signed_roots red]
  have hp (a : F.P) (ha : a ∈ b.roots) : 0 < Lattice.pair a θ := by
    obtain ⟨hi,v,hv,hne,hw⟩ := (b.positive _).mp ha
    exact hpos _ hi _ hv hne hw
  obtain ⟨rank,_⟩ := root_structure K L redL FL dL
  refine ⟨J,b,e,μ,he,fun a ha => hd _ ((hs a).mp ((b.mem_signedRoots _).mpr (.inl ha)))
    (hp _ ha),?_⟩
  intro a
  constructor
  · intro ha
    have ha' := (dL.mem_signedRoots _).mpr (.inl ha)
    obtain ⟨hb,hz⟩ := (hμ a).mp ha'
    refine ⟨?_,hz⟩
    rcases (b.mem_signedRoots _).mp ((hs _).mpr hb) with h|h
    · exact h
    have hn := hp _ h
    rw [neg_pair,hθ a ha'] at hn
    have := rank.support.positive a ha
    omega
  rintro ⟨hb,hz⟩
  have ha := (hμ a).mpr ⟨(hs _).mp ((b.mem_signedRoots _).mpr (.inl hb)),hz⟩
  have h := hp _ hb
  rw [hθ _ ha] at h
  exact rank.support.positive_iff.mpr ⟨ha,h⟩

end
end PhaseTwo.Loop
