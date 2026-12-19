import CharTwo.VertexChangeGrading
import CharTwo.VertexHeightUnbounded

/-!
# Self-injective dimension via a homogeneous residue pairing of arbitrary degree

Exactness of the Koszul complex gives a polynomial basis. The determinant
of the multiplication matrix gives complementary shifts. Their symmetry
alone gives a bijective adjoint after lifting through the height filtration.
-/

noncomputable section
namespace CharTwo.Vertex.Transfer.Height

open Free Regular MvPolynomial Injective
set_option autoImplicit false

variable {σ B K C R : Type} [Field K] [CommRing C] [CommRing R]
    [Algebra K C] [Algebra K R] {H : ℤ → C → Prop} {J : Increasing K R}
    {d : ℕ} {w : B → ℕ} {r : σ → C} {g : B → C}
    (E : Height K J H) (G : Grading (algebraMap K C) H)

include G in
theorem zero_weight [Nontrivial C] (hr : ∀ i, H d (r i)) (hg : ∀ i, H (w i) (g i))
    (hs : Submodule.span K (Set.range (word r g)) = ⊤) : ∃ j, w j = 0 := by
  by_contra! hn
  have he (x : C) (hx : x ∈ Submodule.span K (Set.range (word r g))) :
      G.proj 0 x = 0 := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k,rfl⟩ := hy
      have hk : (0 : ℤ) ≠ weight d w k := by have := hn k.1;unfold weight;omega
      rw [G.on_pure (word_grade G hr hg k),ite_eq_right hk]
    | zero => exact map_zero _
    | add _ _ _ _ hu hv => rw [map_add,hu,hv,add_zero]
    | smul a x _ hu => rw [G.smul,hu,smul_zero]
  have h1 : H 0 1 := by simpa only [map_one] using G.scalar 1
  exact one_ne_zero ((G.fixed h1).symm.trans (he 1 (by rw [hs];trivial)))

variable [IsDomain C]

include E G in
theorem gorenstein_of_basis [Fintype σ] [Fintype B] (hd : 0 < d)
    (hr : ∀ i, H d (r i)) (hg : ∀ i, H (w i) (g i))
    (hi : LinearIndependent K (word r g)) (hs : Submodule.span K (Set.range (word r g)) = ⊤)
    (hw : Symmetric w) : Gorenstein R := by
  let := Transfer.Associated.domain E.equiv E.bottom
  choose s hs' using fun i => E.representative (hr i)
  choose u hu using fun i => E.representative (hg i)
  have U : E.Lifts d w r g s u := ⟨hs',hu⟩
  let Q := U.coarse G hd hr hg hi hs
  let := (aeval (R := K) s).toRingHom.toAlgebra
  have hm (f : Poly σ K) : algebraMap (Poly σ K) R f = aeval s f := rfl
  obtain ⟨b,τ,ht⟩ := hw
  let e := LinearEquiv.ofBijective (Coind.adjoint (A := R) (Q.linearCoord hm b))
    (Q.adjoint_of_surjective hm (U.onto_pairing Q hi ht))
  exact ⟨Q.noetherian,_,Injective.equiv e
    (Coind.bound (Q.moduleBasis hm) (Injective.polynomial K σ (Poly σ K)))⟩

include E G in
theorem gorenstein_from_residue [IsAlgClosed K] [Algebra.FiniteType K C]
    (hc : Connected K H) (hp : ResiduePairing K H) : Gorenstein R := by
  classical
  obtain ⟨d,σ,hσ,r,hr⟩ := system_exists G hc
  obtain ⟨chain,N,ht⟩ := hp d σ r hr
  let := hr.finite_residue
  obtain ⟨B,hB,g,w,_,hg,hi,hs⟩ := bounded_residue G (G.top_of_pairing_at ht)
  have hspan := span_of_residue G hr.pos hr.degree hg hs
  obtain ⟨τ,hτ⟩ := complementary G hg hi hs ht
  obtain ⟨j,hj⟩ := zero_weight G hr.degree hg hspan
  apply E.gorenstein_of_basis G hr.pos hr.degree hg (independent_of_regular chain hi) hspan
  refine ⟨τ j,τ,fun i => ?_⟩
  have := hτ j
  rw [hτ i]
  omega

end CharTwo.Vertex.Transfer.Height
