import PhaseTwo.ManuscriptEmbeddingLiftTerm

/-!
# Equality on a translated flag chart
-/
namespace PhaseTwo.ManuscriptEmbedding.Lift
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular CharTwo.Symbol CharTwo.Highest
open _root_.PhaseTwo.ManuscriptProduct
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {q : d.SectionData} {ρ : F.P} {r s z x : A}


open CharTwo.Bar.FiniteGroup
variable {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {f : G.Point K → V}

variable {a : F.P} {Z : G.Point K → G.Point K → V}

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem Section.compare (q : d.SectionData) {t : G.Point K → V}
    (hf : Section d a f) (ht : Section d a t) (g : G.Point K)
    (he : ∀ u ∈ F.U, f (g*u) = t (g*u)) (y : G.Point K) : f y = t y := by
  apply by_dual (K := K)
  intro ℓ
  obtain ⟨x,hx,hf'⟩ := hf ℓ
  obtain ⟨z,hz,ht'⟩ := ht ℓ
  have hh : G.regularL g⁻¹ x = G.regularL g⁻¹ z := by
    apply upper_ext q (d.inducedSpace_stable _ _ _ hx) (d.inducedSpace_stable _ _ _ hz)
    intro u hu
    rw [←G.regular_apply,←G.regular_apply,G.regular_left,G.regular_left,inv_inv,
      G.regular_apply,G.regular_apply,hf',ht',he u hu]
  have eq : x = z := by
    have h' := congrArg (G.regularL g) hh
    rwa [←mul_apply_eq_comp,←mul_apply_eq_comp,←map_mul,mul_inv_cancel,map_one,
      one_apply_eq_self,one_apply_eq_self] at h'
  rw [←hf',←ht',eq]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem Section.map (hf : Section d a f) (p : V →ₗ[K] W) :
    Section d a (fun g => p (f g)) := fun ℓ => hf (ℓ.comp p)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem Section.translated (hf : Section d a f) (g : G.Point K) :
    Section d a (fun y => f (g*y)) := by
  intro ℓ
  obtain ⟨x,hx,ht⟩ := hf ℓ
  refine ⟨_,d.inducedSpace_stable _ g⁻¹ _ hx,fun y => ?_⟩
  rw [←G.regular_apply,G.regular_left,inv_inv,G.regular_apply,ht]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem Section.torus (hf : Section d a f) (sep : G.separating)
    (g : G.Point K) (t : TorusPoints K F.rank) :
    f (g * F.T.τ t) = (character (-a) t : K) • f g := by
  apply by_dual (K := K)
  intro ℓ
  obtain ⟨x,hx,ht⟩ := hf ℓ
  rw [map_smul,←ht,←ht,←G.regular_apply,←G.regular_right,
    ((induced_iff sep).mp hx).1,map_smul,Pi.smul_apply,G.regular_apply]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem Extension.translate (h : Extension q a (onCell q f) Z) (t : G.Point K)
    (p : Module.End K V) (hp : ∀ g, f (t*g) = p (f g)) (g y : G.Point K) :
    Z (t*g) (t*y) = p (Z g y) := by
  refine ((h.right (t*g)).translated t).compare q ((h.right g).map p)
    (g*q.representative.n) ?_ y
  intro u hu
  rw [←mul_assoc,←mul_assoc,h.value _ _ hu,h.value _ _ hu,onCell,onCell,
    mul_assoc t,mul_assoc t,mul_assoc t,hp]

end
end PhaseTwo.ManuscriptEmbedding.Lift
