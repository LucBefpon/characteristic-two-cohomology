import PhaseTwo.ManuscriptEarlyPWRows
import CharTwo.SymbolBiOrderHighest

/-!
# Exactness of the uncorrected Peter–Weyl rows

The kernel argument uses both consecutive heights. An odd height is
impossible for a nonzero highest vector of the regular biaction.
For surjectivity, lift a pure tensor in a finite auxiliary row and
project to the central character of its left label.
-/

namespace PhaseTwo.Manuscript.PeterWeyl
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.Symbol
open scoped DirectSum TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 550000
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    (q : d.SectionData)

section
variable [IsDomain A]

omit [CharP K 2] [Algebra.FiniteType K A] [IsDomain A] in
private theorem highest_pair {i : F.P × F.P} {a : A}
    (ha : q.big.weights.Highest G.biaction i a) (hn : a ≠ 0) :
    d.Dominant i.2 ∧ i.1 = -d.w₀ i.2 ∧ q.big.weights.ht i = 2 * d.height i.2 := by
  have he := q.match_of_nonzero ha.1 (q.big.highest_nonzero ha hn)
  have hd := q.parameters.dominant_regular (q.big.upper_left ha) hn
  change d.Dominant i.2 ∧ i.1 = -d.w₀ i.2 ∧ d.height i.1 + d.height i.2 = 2 * d.height i.2
  rw [he, map_neg, q.representative.involution, neg_neg, opposite_height q, two_mul]
  exact ⟨q.opposes.dominant q.representative hd, rfl, rfl⟩

include q in
omit [CharP K 2] [Algebra.FiniteType K A] [IsDomain A] in
theorem P_negative {m : ℤ} (hm : m < 0) : P d m = ⊥ := by
  by_contra hn
  let D := q.big.decomposition
  obtain ⟨i,x,hx,hnx,hi⟩ := D.highest (bi_raises q.big.split q.big.unit q.big.up)
    (D.level_stable (2*m)) (fun _ h => D.bound h) hn
  have hle := D.height_le (D.bound hx) hi.1 hnx
  obtain ⟨hd,_,he⟩ := highest_pair q hi hnx
  have := hd.nonneg
  omega

omit [CharP K 2] [IsDomain A] in
theorem rows_kernel (m : ℕ) (x : P d m) :
    rows q m x = 0 ↔ x.val ∈ P d ((m : ℤ)-1) := by
  let D := q.big.decomposition
  have up : D.Raises := bi_raises q.big.split q.big.unit q.big.up
  constructor
  · intro hz
    have hl : x.val ∈ D.level (2*(m:ℤ)-1) := by
      intro g i hi
      by_cases hi' : 2*(m:ℤ) < q.big.weights.ht i
      · exact x.property g i hi'
      have he : q.big.weights.ht i = 2*(m:ℤ) := by omega
      by_contra hn
      have hh := D.proj_highest up (D.level_stable _ g _ x.property) he
      obtain ⟨hd,hop,hi₂⟩ := highest_pair q hh hn
      let j : Label d m := ⟨i.2,hd,by omega⟩
      have h₀ := (component_zero q j x).mp
        (DFunLike.congr_fun hz j)
      have e : label j = i := Prod.ext hop.symm rfl
      rw [e] at h₀
      have hc := congrFun h₀ g⁻¹
      rw [Weights.Split.matrix_apply, inv_inv] at hc
      exact (q.big.highest_nonzero hh hn) hc
    intro g i hi
    change 2*((m:ℤ)-1) < q.big.weights.ht i at hi
    by_cases hi' : 2*(m:ℤ)-1 < q.big.weights.ht i
    · exact hl g i hi'
    have he : q.big.weights.ht i = 2*(m:ℤ)-1 := by omega
    by_contra hn
    have hh := D.proj_highest up (D.level_stable _ g _ hl) he
    have := (highest_pair q hh hn).2.2
    omega
  intro h
  apply DFinsupp.ext
  intro i
  apply (component_zero q i x).mpr
  funext g
  rw [Weights.Split.matrix_apply, h g⁻¹ _ (show 2*((m:ℤ)-1) < q.big.weights.ht (label i)
    from by rw [label_height]; omega), map_zero]
  rfl

variable (hr : d.NoDouble) (hc : F.T.SelfCentralizing)
    (h : q.parameters.RootSpaces) (s : G.Smooth)
include h hr hc s

private theorem lift_tensor {m : ℕ} (i : Label d m)
    (l : d.nabla (label i).1) (r : d.nabla (label i).2) :
    ∃ x : P d m, component q i x = l ⊗ₜ[K] r ∧
      ∀ j : Label d m, j ≠ i → component q j x = 0 := by
  let a := (label i).1
  have had : d.Dominant a := q.opposes.dominant q.representative i.property.1
  let n := (d.properHeight a).toNat
  have han : d.properHeight a = n := (Int.toNat_of_nonneg had.nonneg_proper).symm
  have hop (j : Label d m) : (label j).2 = -d.w₀ (label j).1 := by
    change j.val = -d.w₀ (-d.w₀ j.val)
    rw [map_neg, q.representative.involution, neg_neg]
  have height (j : Label d m) : d.height (label j).1 = m :=
    (opposite_height q j.val).trans j.property.2
  obtain ⟨f,hf,hz⟩ := q.lift_matrix h hc hr s n (label i) ⟨had,han,hop i⟩ l r
  have hv : f.val ∈ q.cell.decomposition.level (2 * d.properHeight a) := by
    rw [han, ← heightCut_succ]
    exact f.property
  let x : P d m := ⟨_, select_height q m a (height i) f.val hv⟩
  refine ⟨x, ?_, ?_⟩
  · let : Module.Finite K (G.Induced d.weights (label i).1) := q.finite _
    apply BigCell.asFunction_injective (label i)
    rw [component_apply]
    funext g
    change q.big.decomposition.matrix q.big.test (label i) (select q (· = central d a) f.val) g = _
    rw [Weights.Split.matrix_apply, select_proj, ite_eq_left (show central d (label i).1 = _ from rfl)]
    exact congrFun hf g
  intro j hji
  rw [component_zero]
  funext g
  change q.big.decomposition.matrix q.big.test (label j) (select q (· = central d a) f.val) g = _
  rw [Weights.Split.matrix_apply, select_proj]
  split
  · next he =>
      have he' : d.centralSize (label j).1 = d.centralSize a := by
        apply Finset.sum_congr rfl
        intro k _
        exact congrArg (fun z : ℤ => |z|) (congrFun he k)
      have hh : d.properHeight (label j).1 = n := by
        rw [← han, Flag.Data.properHeight, he', height]
        exact congrArg (· + d.centralSize a) (height i).symm
      exact congrFun (hz (label j) hh (hop j)
        (fun h' => hji (Subtype.ext (congrArg Prod.snd h')))) g
  · rw [map_zero]
    rfl

theorem rows_onto (m : ℕ) : Function.Surjective (rows q m) := by
  classical
  intro z
  change z ∈ (rows q m).range
  induction z using DirectSum.induction_on with
  | zero => exact Submodule.zero_mem _
  | add _ _ hx hy => exact Submodule.add_mem _ hx hy
  | of i z =>
    change DirectSum.lof K (Label d m) Factor i z ∈ (rows q m).range
    induction z using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | tmul l r =>
      obtain ⟨x, hx, hz⟩ := lift_tensor q hr hc h s i l r
      refine ⟨x, DFinsupp.ext fun j => ?_⟩
      change component q j x = DFinsupp.single i (l ⊗ₜ[K] r) j
      by_cases he : i = j
      · subst j
        rw [DFinsupp.single_eq_same]
        exact hx
      rw [DFinsupp.single_eq_of_ne (Ne.symm he), hz j (Ne.symm he)]

end

/-- Surjectivity, the exact kernel, and the induced isomorphism of the quotient. -/
structure Presentation {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommMonoid W] [Module K W] (π : V →ₗ[K] W) (N : Submodule K V) : Prop where
  onto : Function.Surjective π
  kernel : π.ker = N
  quotient : ∃ e : (V ⧸ N) ≃ₗ[K] W, ∀ x, e (Submodule.Quotient.mk x) = π x

private theorem presentation_of_onto {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommMonoid W] [Module K W] (π : V →ₗ[K] W) {N : Submodule K V}
    (ho : Function.Surjective π) (hk : π.ker = N) : Presentation π N := by
  let : AddCommGroup W := Module.addCommMonoidToAddCommGroup K
  subst N
  exact ⟨ho,rfl,π.quotKerEquivOfSurjective ho,π.quotKerEquivOfSurjective_apply_mk ho⟩

/-- Proposition 3.3 for the printed summed-height filtration. The label
is λ and its two factors have labels λ* and λ. The isomorphism is
induced by the top projections, whose equivariance and inversion formulas
are `rows_action` and `rows_inversion`. -/
theorem proposition3_3 (d : F.Data) (red : G.Reductive) (m : ℕ) :
    Presentation (K := K) (V := ↥(P d m)) (W := Target d m) (rows (d.orderSectionData red) m)
      ((P d ((m:ℤ)-1)).comap (P d m).subtype) := by
  let := red.domain
  let q := d.orderSectionData red
  obtain ⟨rank,hr⟩ := root_structure K G red F d
  apply presentation_of_onto
  · exact rows_onto q hr rank.central (rank.spaces hr) red.smooth m
  · apply Submodule.ext
    intro x
    exact rows_kernel q m x

end
end PhaseTwo.Manuscript.PeterWeyl
