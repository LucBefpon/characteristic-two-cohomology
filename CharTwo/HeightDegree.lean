import CharTwo.HeightHull
import CharTwo.VertexCartanComparison

/-!
# Induced internal grading from a single scaling evaluation

This result applies before the global cohomology is identified with
sections. Stability of the internal grading and the scaling identity
are required on the filtered algebra itself.
-/
namespace CharTwo.AffineGroup.Flag.Data
open Vertex CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {G : AffineGroup K A} {F : G.Flag} [Infinite K]
  {H : ℤ → B → Prop} (d : F.Data) (X : G.AlgebraAction B) (e : B →ₐ[K] K)
  (L : Regular.Grading (algebraMap K B) H)

structure ScaledGrading : Prop where
  stable : ∀ q g x, x ∈ L.part q → X.act g x ∈ L.part q
  value : ∀ (n : ℕ) (x : B), x ∈ L.part n → ∀ z : Kˣ,
    e (X.act (F.T.τ (cocharacter d.η z)) x) = (z : K)^n * e x

namespace ScaledGrading
variable {d X e L} (h : d.ScaledGrading X e L)
include h

omit [Infinite K] in
theorem projection (q : ℤ) (g : G.Point K) (x : B) :
    L.proj q (X.act g x) = X.act g (L.proj q x) := by
  obtain ⟨T,hT⟩ := L.decompose x
  rw [← hT,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [L.on_pure (h.stable j g _ (L.homogeneous j x)),L.on_pure (L.homogeneous j x)]
  split <;> simp only [map_zero]

theorem level {m : ℤ} {x : B} (hx : x ∈ d.W X.rep m) (q : ℤ) :
    L.proj q x ∈ d.W X.rep m := by
  let f : B →ₗ[K] B := { __ := L.proj q, map_smul' := fun c y => L.smul c q y }
  apply (d.split _).level_map (d.split _) f _ hx
  intro g y
  rw [AlgebraAction.act_rep,AlgebraAction.act_rep]
  exact h.projection q g y

theorem degree {q : ℕ} {x : B} (hx : x ∈ L.part q) {i : F.P}
    (hi : x ∈ d.weight X.rep i) (hn : e x ≠ 0) : d.degree i = q := by
  apply sub_eq_zero.mp
  apply powers_separate (K := K)
  intro z
  have he := h.value q x hx z
  rw [← AlgebraAction.act_rep,(d.eig_iff _).mp hi,character_pair,map_smul,smul_eq_mul] at he
  have he' : z^(d.degree i) = z^q :=
    Units.ext ((mul_right_cancel₀ hn he).trans (Units.val_pow_eq_pow_val _ _).symm)
  rw [zpow_sub, zpow_natCast, he', mul_inv_cancel]

theorem matrix_zero {q : ℤ} {x : B} (hx : x ∈ L.part q) {i : F.P} (hi : d.degree i ≠ q) :
    d.matrix X e i x = 0 := by
  rcases lt_or_ge q 0 with hq | hq
  · rw [L.positive hq hx,map_zero]
  lift q to ℕ using hq
  funext g
  rw [matrix_apply]
  by_contra hn
  apply hi
  apply h.degree _ ((d.split _).weight_proj _ _) hn
  apply (d.split _).proj_mem _ (h.stable _ _ x hx)
  intro t _ y hy
  rw [AlgebraAction.act_rep]
  exact h.stable _ _ _ hy

theorem matrix_project (q : ℤ) (x : B) {i : F.P} (hi : d.degree i = q) :
    d.matrix X e i (L.proj q x) = d.matrix X e i x := by
  obtain ⟨T,hT⟩ := L.decompose x
  rw [← hT,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [L.on_pure (L.homogeneous j x)]
  by_cases hj : q = j
  · rw [ite_eq_left hj]
  · rw [ite_eq_right hj,map_zero,h.matrix_zero (L.homogeneous j x) (hi ▸ hj : d.degree i ≠ j)]

theorem induced (p : d.Peaks X e) (full : p.Full) (q : ℕ) (z : d.GrW X) :
    (p.heightIso full).equiv z ∈ d.cartanPiece d.degree q ↔ d.inducedPiece X (L.part q) z := by
  rw [p.heightIso_apply]
  constructor
  · intro hz m
    obtain ⟨x,hx⟩ := (d.heightFiltration X).component_mem m z
    refine ⟨L.proj q x.val,h.level x.property q,L.homogeneous q x.val,?_⟩
    apply p.hull_injective
    apply d.cartan_ext
    intro i
    rw [p.hull_leading,p.top_coeff,p.hull_component]
    by_cases hi : d.height i.val = m
    · rw [ite_eq_left hi,ite_eq_left hi]
      by_cases hq : d.degree i.val = q
      · rw [h.matrix_project _ _ hq]
        have he := congrArg (fun w => (p.hull w).val.coeff i) hx
        erw [p.hull_term m x,p.top_coeff m x,p.hull_component,ite_eq_left hi,ite_eq_left hi] at he
        exact he
      · rw [h.matrix_zero (L.homogeneous q x.val) hq,hz _ hq]
    · rw [ite_eq_right hi,ite_eq_right hi]
  · intro hz i hi
    obtain ⟨x,hx,hq,he⟩ := hz (d.height i.val)
    have ht := p.hull_component (d.height i.val) z i
    rw [ite_eq_left rfl,← he,p.hull_leading,p.top_coeff,ite_eq_left rfl] at ht
    exact ht.symm.trans (h.matrix_zero hq hi)

def associated (h : d.ScaledGrading X e L) (p : d.Peaks X e) (full : p.Full) :
    Transfer.Associated K (d.heightFiltration X) d.degreePart H :=
  (p.heightIso full).associated L (h.induced p full)

end ScaledGrading
end
end CharTwo.AffineGroup.Flag.Data
