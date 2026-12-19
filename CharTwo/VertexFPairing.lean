import CharTwo.VertexFShift
import CharTwo.VertexHeightDimension

/-!
# A homogeneous Cartier criterion for the Artinian pairing

A single shifted operator whose iterates detect every nonzero element
makes every polynomial normalization regular. It also supplies the
homogeneous perfect multiplication trace, in exactly the degree forced
by the occupied shifts of that operator.
-/

noncomputable section
namespace CharTwo.Vertex.FRegular

open MvPolynomial Regular Free
set_option autoImplicit false

variable {σ K R : Type} [Field K] [CommRing R] [Algebra K R] [IsDomain R]
    [IsAlgClosed K] [CharP K 2] {D d : ℕ} {H : ℤ → R → Prop} {r : σ → R} {f : R →+ R}
    (G : Grading (algebraMap K R) H) (hc : Connected K H)

include G hc in
theorem pairing_degree [Fintype σ] [DecidableEq σ] (hf : Exhaustive f)
    (hD : Shift H D f) (hr : System K H d r) :
    Chain r ∅ ∧ ∃ N : ℕ, PairingAt K r H N ∧ d*Fintype.card σ = D+N := by
  let : CharP R 2 := CharP.of_ringHom_of_ne_zero (algebraMap K R) 2 (by decide)
  have h := hf.strong.chain hr
  let := hr.finite_residue
  obtain ⟨N,t,ht,hn,hu⟩ := top_exists G (by exact_mod_cast hr.pos : (0:ℤ) < d) hr.degree
  let := (aeval (R := K) r).toRingHom.toAlgebra
  have he (p : Poly σ K) : algebraMap (Poly σ K) R p = aeval r p := rfl
  obtain ⟨B,hB,⟨E⟩⟩ := module_basis he G hr.pos hr.degree h hu
  obtain ⟨m,hm,hm'⟩ := polynomial_cyclic E hf
  have hs : Socle (generated r Finset.univ) H t :=
    fun {p y} hp hy => hu (by omega) (G.multiply ht hy)
  have h0 : constantCoeff (m t) ≠ 0 := fun hz => hn (socle_zero G hc
    (fun _ hx => scalarTrace_zero he m hx) (scalarTrace_detect he m E hm') hs hz)
  have h1 := shift_lower G he m hr.degree hD hm hu ht h0
  have h2 := shift_upper G he m hr.degree hD hf hm hu ht h0
  have hp := residue_perfect he m E hm'
  obtain ⟨N',φ,hφ,hdeg,hdet⟩ := hp.homogeneous G hc
    (by exact_mod_cast hr.pos : (0:ℤ) < d) hr.degree
  have hN : N = N' := by
    by_contra h'
    exact hn (socle_zero G hc hφ hdet hs (hdeg _ _ (by omega) ht))
  subst N'
  exact ⟨h,N,⟨φ,hφ,hdeg,hdet⟩,by exact_mod_cast le_antisymm h1 h2⟩

include G hc in
theorem pairing (hf : Exhaustive f) (hD : Shift H D f) (hd : ringKrullDim R = D) :
    RegularPairing K H := by
  intro d σ _ _ r hr
  have he := hr.dimension
  rw [Nat.card_eq_fintype_card] at he
  have hσ : D = Fintype.card σ := by exact_mod_cast hd.symm.trans he
  obtain ⟨h,N,hp,hN⟩ := pairing_degree G hc hf hD hr
  have ht : (d-1) * Fintype.card σ = N := by
    rw [Nat.sub_mul,Nat.one_mul,hN,hσ]
    omega
  exact ⟨h,ht.symm ▸ hp⟩

end CharTwo.Vertex.FRegular
