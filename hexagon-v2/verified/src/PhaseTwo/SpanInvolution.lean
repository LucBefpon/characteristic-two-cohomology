import PhaseTwo.SpanSquareKernel

/-! # The tangent at the identity annihilates every even principal minor -/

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


def atIdentity (S : Set (G.Point K)) : Submodule K G.lie where
  carrier := {v | ∀ f : A, (∀ x ∈ S, x.eval f = 0) → v.val.lin f = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro v w hv hw f hf
    change v.val.lin f + w.val.lin f = 0
    rw [hv _ hf,hw _ hf,add_zero]
  smul_mem' := by
    intro c v hv f hf
    change c • v.val.lin f = 0
    rw [hv _ hf,smul_zero]

def involutionTangent (G : AffineGroup K A) : Submodule K G.lie :=
  atIdentity {g | g^2 = 1}

variable {f : A}

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem axes {ι : Type} (sep : G.separating) (hf : G.ε f = 1)
    {S : Finset ι} {u w : ι → A}
    (h : ∀ x y : G.Point K, defect f x y = (∑ i ∈ S, x.eval (u i) * y.eval (w i))^2) :
    f = ∑ i ∈ S, G.ε (u i) • w i ∧ f = ∑ i ∈ S, G.ε (w i) • u i := by
  constructor
  · apply sep
    intro x
    apply frobenius_inj K 2
    change x.eval f ^ 2 = x.eval (∑ i ∈ S, G.ε (u i) • w i)^2
    have hh := h 1 x
    rw [defect,one_mul,Point.one_eval,Algebra.algebraMap_self_apply,hf,mul_one,← pow_two] at hh
    simpa only [Point.one_eval,Algebra.algebraMap_self_apply,map_sum,map_smul,smul_eq_mul] using hh
  apply sep
  intro x
  apply frobenius_inj K 2
  change x.eval f ^ 2 = x.eval (∑ i ∈ S, G.ε (w i) • u i)^2
  have hh := h x 1
  rw [defect,mul_one,Point.one_eval,Algebra.algebraMap_self_apply,hf,mul_one,← pow_two] at hh
  simpa only [Point.one_eval,Algebra.algebraMap_self_apply,map_sum,map_smul,smul_eq_mul,mul_comm]
    using hh

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem diagonal {ι : Type} (hf : G.ε f = 1) {S : Finset ι} {u w : ι → A}
    (h : ∀ x y : G.Point K, defect f x y = (∑ i ∈ S, x.eval (u i) * y.eval (w i))^2)
    {x : G.Point K} (hx : x^2 = 1) :
    x.eval f = x.eval (∑ i ∈ S, u i*w i) := by
  apply frobenius_inj K 2
  change x.eval f ^ 2 = x.eval (∑ i ∈ S, u i*w i)^2
  have hh := h x x
  rw [defect,← pow_two,hx,Point.one_eval,Algebra.algebraMap_self_apply,hf,one_mul,← pow_two] at hh
  simpa only [map_sum,map_mul] using hh

omit [Algebra.FiniteType K A] in
theorem tangent_even (sep : G.separating) (hf : G.ε f = 1)
    (hr : RightSquares G f) (hl : LeftSquares G f) {v : G.lie} (hv : v ∈ involutionTangent G) :
    v.val.lin f = 0 := by
  obtain ⟨S,u,w,h⟩ := square_defect sep hr hl
  have he : v.val.lin f = v.val.lin (∑ i ∈ S, u i*w i) := by
    rw [← sub_eq_zero,← map_sub]
    exact hv _ (fun _ hx => by rw [map_sub,diagonal hf h hx,sub_self])
  obtain ⟨hu,hw⟩ := axes sep hf h
  have hz := congrArg v.val.lin hu
  have hy := congrArg v.val.lin hw
  simp only [map_sum,map_smul,smul_eq_mul] at hz hy
  simp only [map_sum,v.property _ _,Finset.sum_add_distrib] at he
  rwa [← hz,← hy,CharTwo.add_self_eq_zero] at he

theorem EvenWeight.annihilates (h : EvenWeight d lam) (red : G.Reductive) (hd : d.Dominant lam)
    (hf : F.Minor lam f) {v : G.lie} (hv : v ∈ involutionTangent G) : v.val.lin f = 0 :=
  tangent_even (G.separating_of_smooth red.smooth) hf.norm (h.right red hd hf)
    ((h.right red hd hf).left red d hf) hv

theorem EvenWeight.torus (h : EvenWeight d lam) (red : G.Reductive) (hd : d.Dominant lam)
    {v : G.lie} (hv : v ∈ involutionTangent G) (ht : v ∈ subgroupLie F.T.τ.range) :
    F.T.dChar lam v = 0 := by
  let f := principalMinor red F d lam hd
  have hf : F.Minor lam f := principalMinor_spec red F d lam hd
  have he : F.T.dChar (-lam) v = v.val.lin f := by
    apply F.T.dChar_eq ht
    intro t
    rw [← one_mul (F.T.τ t),minor_torus hf,Point.one_eval,Algebra.algebraMap_self_apply,hf.norm,
      mul_one]
  rwa [F.T.dChar_neg ht,h.annihilates red hd hf hv,neg_eq_zero] at he

end
end PhaseTwo.Span
