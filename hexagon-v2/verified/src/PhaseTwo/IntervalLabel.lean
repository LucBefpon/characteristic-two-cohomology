import PhaseTwo.IntervalUpper
import PhaseTwo.ResidualRootRank

/-!
# The residual open normalizer of an inclusion

Given the two ambient open labels w and v, the transverse Weyl action
is v on the quotient by the anti-invariant characters for w. A residual
representative is unique up to torus conjugacy.
-/
namespace PhaseTwo.Interval
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Span _root_.PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}
    {n y : G.Point K} {x : Null G} {red : G.Reductive}

variable [Algebra.FiniteType K B] {M : AffineGroup K B} {D : M.Flag} {dM : D.Data}
    {e : M.Hom G} {ρ : F.P →ₗ[ℤ] D.P} {v : F.P ≃ₗ[ℤ] F.P}
    {m m' : M.Point K} {u : D.P ≃ₗ[ℤ] D.P}

structure Label (F : G.Flag) (D : M.Flag) (e : M.Hom G) (n y : G.Point K)
    (m : M.Point K) (u : D.P ≃ₗ[ℤ] D.P) : Prop where
  inv : m⁻¹ = m
  imp : D.Implements m u.toLinearMap
  dense : OpenAt D m
  upper : UpperConj F y (e.point m*n)

omit [Algebra.FiniteType K A] in
theorem pick (h : Placement F D e n ρ) (redM : M.Reductive) (dM : D.Data)
    (ho : OpenAt F y) (ht : UpperConj F y (e.point m*n)) (hi : m^2 = 1) :
    ∃ (m' : M.Point K) (u : D.P ≃ₗ[ℤ] D.P), Label F D e n y m' u ∧ IsConj m m' := by
  obtain ⟨m',hc,hmi,hm',u,hu,_⟩ := exists_open_normalizer redM dM m hi
  exact ⟨_,_,⟨hmi,hu,hm',h.open_pull redM ho ht hc hm'⟩,hc⟩

omit [Algebra.FiniteType K B] in
theorem same_action (h : Placement F D e n ρ) (red : G.Reductive) (d : F.Data)
    (ho : OpenAt F y) (hy : F.Implements y v.toLinearMap)
    {u' : D.P ≃ₗ[ℤ] D.P} (l : Label F D e n y m u) (l' : Label F D e n y m' u') : u = u' := by
  apply LinearEquiv.ext
  intro b
  obtain ⟨a,rfl⟩ := h.onto b
  rw [← h.restrict red d ho hy l.imp l.upper,← h.restrict red d ho hy l'.imp l'.upper]

theorem same_label (h : Placement F D e n ρ) (red : G.Reductive) (d : F.Data)
    (redM : M.Reductive) (dM : D.Data)
    (ho : OpenAt F y) (hy : F.Implements y v.toLinearMap)
    {u' : D.P ≃ₗ[ℤ] D.P} (l : Label F D e n y m u) (l' : Label F D e n y m' u') :
    IsConj m m' := by
  obtain rfl := same_action h red d ho hy l l'
  obtain ⟨t,_,ht⟩ := conjugate_lifts_by_torus redM dM l'.imp l.imp l'.inv l.inv
  exact isConj_iff.mpr ⟨t,ht⟩

variable {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s} {hs : Function.Surjective π}
    {hu : Function.Surjective ρ}

theorem placed (red : G.Reductive) (redM : M.Reductive) (hn : F.Implements n w.toLinearMap)
    (h : Anti F w n hs) (p : Plus F w n hu) (he : FixedEmbedding F n hs e)
    (b : FixedBase d w e dM ρ) : Placement F D e n ρ := by
  refine ⟨?_,fun _ hx => b.positive_map red redM h p he hx,b.onto,?_⟩
  · intro x
    have hc := ((he.image _).mp ⟨x,rfl⟩).2
    have ht := congrArg (n * ·) hc
    rw [← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul] at ht
    exact ht
  intro m u hm
  obtain ⟨v,hv,huv,_⟩ := b.normalizer h p he hm
  refine ⟨w.trans v,hv.mul hn,fun a => ?_⟩
  rw [LinearEquiv.trans_apply,huv,p.restrict]

end
end PhaseTwo.Interval
