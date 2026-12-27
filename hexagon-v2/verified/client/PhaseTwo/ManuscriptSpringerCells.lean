import PhaseTwo.ManuscriptSpringerSaturation

/-!
# Root coordinates on the unipotent radical and the opposite big cell
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

open MvPolynomial

abbrev Patch (G : AffineGroup K A) (ι : Type) := G.Point (MvPolynomial ι K)

def atPoint (y : Patch G ι) (t : ι → K) : G.Point K := Point.extend (MvPolynomial.aeval t) y

theorem patch_eval (y : Patch G ι) (t : ι → K) (a : A) :
    (atPoint y t).eval a = MvPolynomial.aeval t (y.eval a) := rfl

def product (l : Patch G ι) (u : Patch G σ) : Patch G (ι ⊕ σ) :=
  let x := Point.extend (MvPolynomial.rename Sum.inl) l
  let y := Point.extend (MvPolynomial.rename Sum.inr) u
  x*y*x⁻¹

theorem at_rename {τ : Type} (v : Patch G ι) (t : τ → K) (a : ι → τ) :
    atPoint (Point.extend (MvPolynomial.rename a) v) t = atPoint v (t ∘ a) := by
  unfold atPoint
  rw [Point.extend_extend]
  suffices (MvPolynomial.aeval t).comp (MvPolynomial.rename a) =
      MvPolynomial.aeval (t ∘ a) by rw [this]
  apply MvPolynomial.algHom_ext
  intro i
  simp

theorem at_product (l : Patch G ι) (u : Patch G σ) (t : ι ⊕ σ → K) :
    atPoint (product l u) t =
      atPoint l (t ∘ Sum.inl) * atPoint u (t ∘ Sum.inr) * (atPoint l (t ∘ Sum.inl))⁻¹ := by
  rw [← at_rename l,← at_rename u]
  simp only [atPoint,product,map_mul,map_inv]

def omitVar (i : ι) (v : {j // j ≠ i} → K) (j : ι) : K := if h : j ≠ i then v ⟨j,h⟩ else 0

def wall (u : Patch G ι) (i : ι) : Patch G {j // j ≠ i} :=
  Point.extend (MvPolynomial.aeval (fun j : ι =>
    if h : j ≠ i then (X (⟨j,h⟩ : {j // j ≠ i}) : MvPolynomial _ K) else 0)) u

theorem at_wall (u : Patch G ι) (i : ι) (v : {j // j ≠ i} → K) :
    atPoint (wall u i) v = atPoint u (omitVar i v) := by
  let f (j : ι) := if h : j ≠ i then (X (⟨j,h⟩ : {j // j ≠ i}) : MvPolynomial _ K) else 0
  have he : (MvPolynomial.aeval v).comp (MvPolynomial.aeval f) =
      MvPolynomial.aeval (omitVar i v) := by
    apply MvPolynomial.algHom_ext
    intro j
    by_cases hj : j = i
    · subst j
      simp [f,omitVar]
    simp [f,omitVar,hj]
  unfold atPoint wall
  rw [Point.extend_extend,he]

theorem wall_hit (u : Patch G ι) (i : ι) (t : ι → K) (ht : t i = 0) :
    ∃ v, atPoint (wall u i) v = atPoint u t := by
  refine ⟨fun j => t j.val,?_⟩
  rw [at_wall]
  congr 1
  funext j
  by_cases hj : j = i
  · subst j
    simp [omitVar,ht]
  simp [omitVar,hj]

/-- Order the negative roots so the indicated one is last.
The negative simple-root subgroup normalizes the unipotent radical of its
minimal parabolic, obtained by setting the corresponding coordinate to zero. -/
def WallFactor (l u : Patch G ι) (i : ι) : Prop :=
  ∃ dl : Patch G {j // j ≠ i}, ∀ t : ι → K, ∃ v h, atPoint l t = atPoint dl v * h ∧
    ∀ z : ι → K, z i = 0 →
      ∃ w : ι → K, w i = 0 ∧ h*atPoint u z*h⁻¹ = atPoint u w

structure Cells (p : ℕ) (G : AffineGroup K A) (ι : Type) where
  borel : Subgroup (G.Point K)
  u : Patch G ι
  l : Patch G ι
  simple : Finset ι
  unipotent : ∀ t, Power p (atPoint u t)
  triangulate : ∀ x : G.Point K, Power p x → ∃ g : G.Point K, ∃ v, x = g * atPoint u v * g⁻¹
  normal : ∀ b ∈ borel, ∀ t, ∃ v, b * atPoint u t * b⁻¹ = atPoint u v
  big : ∃ a : A, (1 : G.Point K).eval a ≠ 0 ∧
    ∀ g : G.Point K, g.eval a ≠ 0 → ∃ t, ∃ b ∈ borel, g = atPoint l t * b
  factor : ∀ i ∈ simple, WallFactor l u i

end
end PhaseTwo.ManuscriptSpringer
