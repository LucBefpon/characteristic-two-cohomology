import PhaseTwo.HeightKernelLabel
import PhaseTwo.UpperFieldModel

/-! # Weight support, height and cohomological degree on upper vectors -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {H : AffineGroup K B}

open CharTwo.Symbol CharTwo.Extension.ConstantRees ABDegree
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] {F : G.Flag}
    {d : F.Data} (red : G.Reductive) (a : d.UpperIso (G.extUntwist red.smooth))

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem support {X : G.AlgebraAction R} (u : d.UpperIso X)
    (P : Submodule K R) (hp : Weights.Stable X.rep.onPoints P)
    (w : d.Λ → Prop) (hm : ∀ (i : d.Λ) (c : K), c ≠ 0 → ((u.monomial i c).val ∈ P ↔ w i))
    (x : X.upperFixed F) : x.val ∈ P ↔ ∀ i, (u.equiv x).coeff i ≠ 0 → w i := by
  constructor
  · intro hx i hi
    have h := (d.split X.rep).proj_mem (fun t _ => hp t) hx i.val
    rw [u.projected] at h
    exact (hm i _ hi).mp h
  intro hx
  change (X.upperFixed F).val x ∈ P
  rw [← u.monomial_total x,map_sum]
  exact P.sum_mem fun i hi => (hm i _ (Finsupp.mem_support_iff.mp hi)).mpr
    (hx i (Finsupp.mem_support_iff.mp hi))

theorem ext_degree (q : ℕ) (x : (G.extUntwist red.smooth).upperFixed F) :
    x.val.val ∈ G.FirstExtq q ↔ ∀ i, (a.equiv x).coeff i ≠ 0 → d.degree i.val = q := by
  apply support a (piece G q) ((retract_ext red q).stable (fun _ _ _ => Submodule.mem_top)) _
    _ x
  intro i c hc
  have hh := a.monomial_highest i c
  exact ⟨fun hx => (d.ext_highest_labels red hx (a.monomial_ne i hc) hh).2.1,
    HeightKernel.highest_homogeneous red d hh⟩

theorem ext_height (m : ℤ) (x : (G.extUntwist red.smooth).upperFixed F) :
    x.val ∈ d.W (G.extUntwist red.smooth).rep m ↔
      ∀ i, (a.equiv x).coeff i ≠ 0 → d.height i.val ≤ m := by
  refine support a _ ((d.split _).level_stable m) (fun i => d.height i.val ≤ m) ?_ x
  intro i c hc
  have hh := a.monomial_highest i c
  have hn := a.monomial_ne i hc
  exact ⟨fun hx => d.W_weight _ hx hh.1 hn,fun hle => d.W_mono _ hle
    ((d.extRows red).highest_level (d.orderSectionData red) hh hn).2.1⟩

end PhaseTwo.UpperField
