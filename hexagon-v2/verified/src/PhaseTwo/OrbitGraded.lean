import ExtensionA204.FaceAndDoubleRees

/-!
# Graded maps for the tangent cone of a quotient

For a quotient of filtered rings with the image filtration the graded map
is onto. The graded inclusion from a subalgebra containing squares still
contains squares, for the induced filtration.
-/
namespace PhaseTwo.Orbit
open CharTwo CharTwo.Symbol CharTwo.Extension.TangentAndRees
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {K R S : Type} [Field K] [CommRing R] [Algebra K R]
  [CommRing S] [Algebra K S] {W V : ℕ → Ideal R} [Filtration W] [Filtration V]

def changeGr (K : Type) [Field K] [Algebra K R] (h : W = V) :
    Gr W ≃ₐ[K] Gr V := by
  subst V
  exact AlgEquiv.refl

theorem changeGr_term (h : W = V) {q : ℕ} {x : R} (hx : x ∈ W q) :
    changeGr K h (term W q x hx) = term V q x (by rw [← h]; exact hx) := by
  subst V
  rfl

def gradedQuot (f : R →ₐ[K] S) (m : Ideal R) :
    Gr (adic m) →ₐ[K] Gr (adic (Ideal.map f.toRingHom m)) :=
  mapGrAlg f (fun n x hx => by
    change f x ∈ Ideal.map f.toRingHom m ^ n
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hx)

theorem gradedQuot_term (f : R →ₐ[K] S) (m : Ideal R)
    {q : ℕ} {a : R} (ha : a ∈ adic m q) :
    gradedQuot f m (term (adic m) q a ha) =
      term (adic (Ideal.map f.toRingHom m)) q (f a) (by
        change f a ∈ Ideal.map f.toRingHom m ^ q
        rw [← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ ha) := by
  unfold gradedQuot
  rw [mapGrAlg_term]

theorem gradedQuot_surj {f : R →ₐ[K] S} (m : Ideal R) (hf : Function.Surjective f) :
    Function.Surjective (gradedQuot f m) := by
  intro z
  induction z using gr_induction _ with
  | zero => exact ⟨0,map_zero _⟩
  | add a b ha hb =>
    obtain ⟨u,rfl⟩ := ha
    obtain ⟨v,rfl⟩ := hb
    exact ⟨u+v,map_add _ _ _⟩
  | hom q a ha =>
    have h : a ∈ Ideal.map f.toRingHom (m^q) := by rw [Ideal.map_pow]; exact ha
    obtain ⟨b,hb,he⟩ := (Ideal.mem_map_iff_of_surjective _ hf).mp h
    refine ⟨term (adic m) q b hb,?_⟩
    rw [gradedQuot_term]
    exact term_congr _ he

theorem grIncl_squares [CharP K 2] (m : Ideal R) (U : Subalgebra K R)
    (hs : ∀ x : R, x^2 ∈ U) (z : Gr (adic m)) :
    ∃ y, grIncl m U y = z^2 := by
  induction z using gr_induction _ with
  | zero => exact ⟨0,by rw [map_zero,zero_pow (by decide : 2 ≠ 0)]⟩
  | add a b ha hb =>
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hb
    exact ⟨u+v,by rw [map_add,hu,hv,AffineGroup.add_sq K]⟩
  | hom q a ha =>
    have hm : a*a ∈ U := by rw [← sq]; exact hs a
    have h : (⟨a*a,hm⟩ : U) ∈ subFilt m U (q+q) :=
      Symbol.mul_mem (W := adic m) ha ha
    refine ⟨term _ _ _ h,?_⟩
    rw [grIncl_term,sq,term_mul]

end
end PhaseTwo.Orbit
