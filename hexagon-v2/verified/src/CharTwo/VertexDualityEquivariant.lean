import CharTwo.VertexDualityRational
import CharTwo.VertexDuality

/-!
# An equivariant weighted polynomial presentation

One existential construction supplies the variables, strictly positive
weights, quotient map and its coaction.  It applies to any normalization
of the given form, including zero-dimensional ones.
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

open AffineGroup

def Linear (X : G.AlgebraAction (PolyRing K σ ι)) : Prop :=
  ∀ g, ∀ p ∈ linearForms K σ ι, X.act g p ∈ linearForms K σ ι

structure Presented (W : IndexedAlgebra K R ℤ) (Y : G.AlgebraAction R) (d : ℕ)
    (r : σ → R) (e : ι → ℕ) (x : ι → R) (X : G.AlgebraAction (PolyRing K σ ι)) : Prop where
  positive : ∀ i, 0 < e i
  homogeneous : ∀ i, x i ∈ W.space (e i)
  onto : Function.Surjective (present K r x)
  equivariant : X.Equivariant Y (present K r x)
  linear : Linear X
  graded : Graded (polynomials K σ d e) X
  central : CentralTrivial X

include hd in
theorem equivariant_of_points {P : Type} [CommRing P] [Algebra K P] (X : G.AlgebraAction P)
    (f : P →ₐ[K] R) (he : ∀ g p, f (X.act g p) = Y.act g (f p)) : X.Equivariant Y f := by
  apply AlgebraAction.equivariant_iff.mpr
  have hh := (Representation.intertwines_points hd X.rep Y.rep f.toLinearMap).mpr
    (fun g p => by rw [X.act_rep,Y.act_rep]; exact (he g p).symm)
  exact hh

variable [Fintype σ] [Fintype B]
    (N : Internal W) (F : Vertex.Free.Presentation K (fun j z => z ∈ W.space j) d w r g)

include h hd hy h0 F N in
theorem presentation : ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ) (x : ι → R)
    (X : G.AlgebraAction (PolyRing K σ ι)), Presented W Y d r e x X := by
  classical
  let J := Option {t : B // 0 < w t}
  let a : J → ℕ := fun z => z.elim d (fun t => w t.val)
  have ha (j : J) : 0 < a j := by
    cases j with
    | none => exact F.pos
    | some t => exact t.property
  let α : J → Type := fun j => Fin (Module.finrank K (W.space (a j)))
  have hf (i : ℤ) : Module.Finite K (W.space i) :=
    Vertex.Duality.finite_degree (U := W) F N i
  let b : ∀ j, Module.Basis (α j) K (W.space (a j)) := fun j => Module.finBasis K _
  let u : σ → W.space (a none) := fun s => ⟨r s,F.parameter s⟩
  obtain ⟨X,hX⟩ := AlgebraAction.of_regular hd
    (Family.pointAction b h none u) (Family.regular b h none u)
  refine ⟨Sigma α,inferInstance,fun i => a i.1,Family.input b,X,
    fun i => ha i.1,Family.input_pure b,Family.onto b F h0 (fun t ht => ⟨some ⟨t,ht⟩,rfl⟩),
    equivariant_of_points hd X _ ?_,?_,?_,?_⟩
  · intro k p
    rw [hX]
    exact Family.intertwines b h none u k p
  · intro k p hp
    rw [hX]
    exact Family.linear b h none u k p hp
  · intro k l p hp
    rw [hX]
    exact Family.graded b h none u k l p hp
  intro k hk p
  rw [hX]
  exact DFunLike.congr_fun (Family.central b h none u k hy hk) p

end
end CharTwo.Canonical.Ambient
