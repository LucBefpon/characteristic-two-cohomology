import CharTwo.VertexOrbitOpenGeneric
import CharTwo.VertexOrbit

/-!
# Translation of free charts and the open orbit

For a dominant orbit map the translates of one nonempty free chart
cover the entire group. The cover criterion here is the unit ideal,
so it remains valid on arbitrary test algebras.
-/
namespace CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
open AffineGroup

def charts (i : B →ₐ[K] A) := {s : B | s ≠ 0 ∧ FreeOn i s}

theorem Covers.comp {R : Type} [CommRing R] [Algebra K R]
    {i : B →ₐ[K] A} {U : Set B} (h : Covers i U) (f : A →ₐ[K] R) :
    Covers (f.comp i) U := by
  unfold Covers at *
  change Ideal.span ((f ∘ i) '' U) = ⊤
  rw [Set.image_comp,←Ideal.map_span,h,Ideal.map_top]

theorem Covers.finite {i : B →ₐ[K] A} {U : Set B} (h : Covers i U) :
    ∃ T : Finset B, (T : Set B) ⊆ U ∧ Covers i T := by
  classical
  obtain ⟨S,hs,ht⟩ := (Ideal.span_eq_top_iff_finite _).mp h
  choose x hx using fun a : S => hs a.property
  refine ⟨Finset.univ.image x,?_,?_⟩
  · intro b hb
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hb
    exact (hx a).1
  unfold Covers
  apply top_unique
  rw [←ht]
  refine Ideal.span_mono fun a ha => ⟨x ⟨a,ha⟩,?_,(hx ⟨a,ha⟩).2⟩
  exact Finset.mem_image.mpr ⟨_,Finset.mem_univ ⟨a,ha⟩,rfl⟩

variable {G : AffineGroup K A} (X : G.AlgebraAction B) (y : B →ₐ[K] K)

theorem basic_translate {s : B} (hs : BasicOn (X.orbitAt y) s) (g : G.Point K) :
    BasicOn (X.orbitAt y) (X.act g s) := by
  let l : B ≃ₐ[K] B := AlgEquiv.ofAlgHom (X.act g) (X.act g⁻¹)
    (by rw [←X.act_mul,mul_inv_cancel,X.act_one]) (by rw [←X.act_mul,inv_mul_cancel,X.act_one])
  let m : A ≃ₐ[K] A := AlgEquiv.ofAlgHom (Arc.leftPull g) (Arc.leftPull g⁻¹)
    (by rw [←Arc.leftPull_mul,mul_inv_cancel,Arc.leftPull_one])
    (by rw [←Arc.leftPull_mul,inv_mul_cancel,Arc.leftPull_one])
  exact hs.translate l m (fun b => (X.orbitAt_act y g b).symm)

variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem covers_of_points {i : B →ₐ[K] A} {U : Set B}
    (h : ∀ p : A →ₐ[K] K, ∃ s ∈ U, p (i s) ≠ 0) : Covers i U := by
  by_contra he
  obtain ⟨M,hM,hj⟩ := Ideal.exists_le_maximal _ he
  obtain ⟨p,hp⟩ := Vertex.maximal_character K M
  obtain ⟨s,hs,hn⟩ := h p
  exact hn (RingHom.mem_ker.mp (by rw [hp];exact hj (Ideal.subset_span ⟨s,hs,rfl⟩)))

theorem orbit_cover_domain [IsDomain A] (hi : Function.Injective (X.orbitAt y)) :
    Covers (X.orbitAt y) (charts (X.orbitAt y)) := by
  let := Function.Injective.isDomain (X.orbitAt y) hi
  obtain ⟨s,hs,hb⟩ := generic_basis (X.orbitAt y)
  obtain ⟨z,hz⟩ : ∃ z : G.Point K, z.eval (X.orbitAt y s) ≠ 0 := by
    by_contra! he
    exact hs (hi (G.separating_of_reduced fun z => by rw [he,map_zero,map_zero]))
  apply covers_of_points
  intro p
  let x : G.Point K := ⟨p⟩
  let g := x * z⁻¹
  have hn : p (X.orbitAt y (X.act g s)) ≠ 0 := by
    change G.regular (X.orbitAt y (X.act g s)) x ≠ 0
    rw [X.orbitAt_act,G.regular_left,show g⁻¹*x = z by
      rw [show g = x*z⁻¹ from rfl,mul_inv_rev,inv_inv,inv_mul_cancel_right]]
    exact hz
  have hc : X.orbitAt y (X.act g s) ≠ 0 := fun he => hn (by rw [he,map_zero])
  exact ⟨_,⟨fun he => hc (by rw [he,map_zero]),
    FreeOn.of_basis _ _ hc (basic_translate X y hb g)⟩,hn⟩

theorem orbit_cover [CharP K 2] (red : G.Reductive) (hi : Function.Injective (X.orbitAt y)) :
    Covers (X.orbitAt y) (charts (X.orbitAt y)) := by
  let := red.domain
  exact orbit_cover_domain X y hi

end
end CharTwo.OrbitOpen
