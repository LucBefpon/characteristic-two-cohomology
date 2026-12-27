import CharTwo.VertexDualityAll

/-!
# Equivariant local duality for a weighted polynomial presentation

The cohomological codimension is the number of variables minus D.
The internal shift is the sum of their weights.  The presentation,
its coaction, and the trivialization of the determinant are conclusions.
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
open MvPolynomial
set_option autoImplicit false
variable {K R ι : Type} [Field K] [CommRing R] [Algebra K R]
    {σ B : Type} {d : ℕ} {w : B → ℕ} {r : σ → R} {g : B → R}
    {W : IndexedAlgebra K R ℤ}
    {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {Y : G.AlgebraAction R} (h : Graded W Y) (hd : G.separating)
    (hy : CentralTrivial Y) (h0 : ∀ x ∈ W.space 0, ∃ c : K, x = c • (1 : R))
    (hc : CharacterFree G) {D : ℕ}

/-- A homogeneous polynomial normalization with a symmetric module basis. -/
def Normalization (W : IndexedAlgebra K R ℤ) (D : ℕ) : Prop :=
  ∃ (d : ℕ) (σ B : Type) (_ : Fintype σ) (_ : Fintype B)
    (w : B → ℕ) (r : σ → R) (g : B → R) (b : B) (τ : B ≃ B),
    Vertex.Free.Presentation K (fun j z => z ∈ W.space j) d w r g ∧
    D = Fintype.card σ ∧ w b = (d-1)*Fintype.card σ ∧ ∀ j, w j + w (τ j) = w b

/-- The actual ordinary Ext description of the graded canonical module.
The polynomial ring has variables on ι ⊕ σ, identified by `flatten`. -/
def PolynomialComparison (h : Graded W Y) (D : ℕ) : Prop :=
  ∃ (σ ι : Type) (_ : Fintype σ) (_ : Fintype ι) (d : ℕ) (e : ι → ℕ)
    (r : σ → R) (x : ι → R) (X : G.AlgebraAction (PolyRing K σ ι)),
      D = Fintype.card σ ∧ (∀ i, 0 < weights σ d e i) ∧ Presented W Y d r e x X ∧
      ∃ (_ : Algebra (PolyRing K σ ι) R) (_ : IsScalarTower K (PolyRing K σ ι) R)
        (O : Volume X) (hd : G.separating) (H : Compatible X Y),
        (∀ p, algebraMap (PolyRing K σ ι) R p = present K r x p) ∧
        Over (polynomials K σ d e) W ∧
        Bridge (polynomials K σ d e) h H O.V hd D (Fintype.card (ι ⊕ σ) - D)
          (∑ i, weights σ d e i) ∧
        ∀ i k, i + k = Fintype.card (ι ⊕ σ) → ∀ j : ℤ,
          Component (polynomials K σ d e) h H O.V i k (∑ a, weights σ d e a) j

variable [CharP K 2] [IsDomain R] (N : Internal W)

include N hd hy h0 hc in
theorem polynomial_comparison (F : Normalization W D) (hg : h.FixedGenerator D D)
    (hz : ∀ k, k ≠ D → ∀ j, Subsingleton (LocalCohomology W k j)) :
    PolynomialComparison h D := by
  obtain ⟨d,σ,B,hσ,hB,w,r,g,b,τ,F,rfl,he,ht⟩ := F
  obtain ⟨ι,hι,e,x,X,hx⟩ := presentation h hd hy h0 N F
  obtain ⟨O⟩ := hx.linear.volume hd hc hx.central
  let := (present K r x).toRingHom.toAlgebra
  have hR : ∀ p, algebraMap (PolyRing K σ ι) R p = present K r x p := fun _ => rfl
  have ts := tower hR
  have hp : Over (polynomials K σ d e) W := over F hR hx.homogeneous
  have H : Compatible X Y := fun k p => AffineGroup.AlgebraAction.Equivariant.on_act hx.equivariant k p
  obtain ⟨Z⟩ := ambient_generator N F hR hx.homogeneous ht he
  obtain ⟨z,hz',hf⟩ := hg
  refine ⟨σ,ι,hσ,hι,d,e,r,x,X,rfl,weights_pos F.pos hx.positive,hx,
    inferInstance,ts,O,hd,H,hR,hp,?_⟩
  rw [weights_sum]
  have T := bridge (polyInternal K σ d e) N hp hz' Z hd H hx.graded h h0 hc hx.central hy O.V
    O.determinant hf
  refine ⟨T,fun i k hik => T.all hz ?_⟩
  rw [hik,Fintype.card_sum]
  omega

end
end CharTwo.Canonical.Ambient
