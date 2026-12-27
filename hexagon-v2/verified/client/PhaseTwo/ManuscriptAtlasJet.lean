import PhaseTwo.ManuscriptEmbeddingChartAction

/-!
# First derivatives of vector-valued regular functions
-/
namespace PhaseTwo.ManuscriptEmbedding.Atlas
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace CharTwo.Bar.FiniteGroup
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {X : G.AlgebraAction R}
    {T L : Subalgebra K E} {Z P : Ideal T} {I : Ideal L}

variable {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {w : G.lie} {f f' : G.Point K → V} {x x' : V}

def Jet (w : G.lie) (f : G.Point K → V) (x : V) : Prop :=
  ∃ t : V ⊗[K] A, (∀ g : G.Point K, Bar.FiniteGroup.slice g.eval.toLinearMap t = f g) ∧ Bar.FiniteGroup.slice w.val.lin t = x

theorem Jet.unique (h : Jet w f x) (h' : Jet w f' x') (sep : G.separating)
    (eq : ∀ g, f g = f' g) : x = x' := by
  obtain ⟨s,hs,rfl⟩ := h
  obtain ⟨t,ht,rfl⟩ := h'
  rw [sep.tensor (s := s) (t := t) (fun g => by rw [hs,ht,eq])]

theorem Jet.map (h : Jet w f x) (p : V →ₗ[K] W) : Jet w (fun g => p (f g)) (p x) := by
  obtain ⟨s,hs,rfl⟩ := h
  exact ⟨TensorProduct.map p LinearMap.id s,fun g => by rw [Bar.FiniteGroup.slice_map,hs],Bar.FiniteGroup.slice_map ..⟩

theorem Jet.subspace (h : Jet w f x) (sep : G.separating) (U : Submodule K V)
    (hf : ∀ g, f g ∈ U) : x ∈ U := by
  apply (Submodule.Quotient.mk_eq_zero U).mp
  have ht : Jet w (fun _ => (0 : V ⧸ U)) 0 :=
    ⟨0,fun _ => map_zero _,map_zero _⟩
  exact (h.map U.mkQ).unique ht sep (fun g => (Submodule.Quotient.mk_eq_zero U).mpr (hf g))

theorem Jet.mul {a b : G.Point K → E} {u v : E} (h : Jet w a u) (k : Jet w b v) :
    Jet w (fun g => a g * b g) (a 1 * v + b 1 * u) := by
  obtain ⟨s,hs,rfl⟩ := h
  obtain ⟨t,ht,rfl⟩ := k
  refine ⟨s*t,fun g => ?_,?_⟩
  · rw [←specialize_apply,map_mul,specialize_apply,specialize_apply,hs,ht]
  rw [slice_product,←hs 1,←ht 1]
  rfl

variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E] [IsDomain R] [CharP R 2]

theorem Jet.base (a : R) :
    Jet w (fun g => translate X E g (algebraMap R E a)) (diff X E w (algebraMap R E a)) := by
  have h : Jet w (fun g => X.act g a) (X.rep.action w.val a) :=
    ⟨X.rep.coact a,fun g => X.act_rep g a,rfl⟩
  simp only [diff_base,translate_base]
  exact h.map (IsScalarTower.toAlgHom K R E).toLinearMap

theorem quotient_rule {a b : G.Point K → E} {u v y : E}
    (ha : Jet w a u) (hb : Jet w b v) (sep : G.separating)
    (e : ∀ g, translate X E g y * b g = a g) :
    diff X E w y * b 1 = u - y * v := by
  obtain ⟨r,s,hs,he⟩ := Jacobson.clear_square R y
  have hn := Jacobson.denominator_ne_zero E hs
  have h := ((Jet.base (X := X) r).mul hb).unique ((Jet.base (X := X) (s^2)).mul ha) sep
    (fun g => by rw [←he,map_mul,←e g]; ring)
  have e1 := e 1
  rw [ChartModel.translate_one] at e1
  rw [ChartModel.translate_one,ChartModel.translate_one,←he,←e1,diff_leibniz w] at h
  apply mul_left_cancel₀ hn
  linear_combination h

end
end PhaseTwo.ManuscriptEmbedding.Atlas
