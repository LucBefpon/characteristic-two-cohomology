import PhaseTwo.OrbitFieldAction

/-! # Descent of the induced filtration and strictness by scalar coefficients -/
namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 840000
variable {K L B C D E : Type} [Field K] [Field L] [Algebra K L]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra L C]
    [CommRing D] [Algebra K D] [CommRing E] [Algebra L E]
    {i : B →+* C} {j : D →+* E} (h : Scalar.Extends K L i) (k : Scalar.Extends K L j)
    {I : Ideal B} {J : Ideal C} {U : Ideal D} {V : Ideal E}
    (hi : I.map i = J) (hj : U.map j = V)
    (v : B →ₐ[K] D) (w : C →ₐ[L] E) (e : ∀ b, w (i b) = j (v b))

include h k hj e in
theorem comap_map : (U.comap v.toRingHom).map i = V.comap w.toRingHom := by
  subst V
  apply h.ideal_eq
  · intro b hb
    change w (i b) ∈ U.map j
    rw [e]
    exact Ideal.mem_map_of_mem _ hb
  intro c hc u
  change v (h.part u c) ∈ U
  rw [← h.part_natural k v w e]
  exact k.part_mem u hc

include h k hi hj e in
theorem strict_descend (hs : ∀ y, y ∈ V ↔ ∃ x ∈ J, w x = y) (d : D) :
    d ∈ U ↔ ∃ b ∈ I, v b = d := by
  subst J V
  rw [← k.map_mem_iff,hs]
  constructor
  · rintro ⟨c,hc,he⟩
    obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
    refine ⟨h.part u c,h.part_mem u hc,?_⟩
    rw [← h.part_natural k v w e,he,k.part_apply,hu,one_smul]
  rintro ⟨b,hb,rfl⟩
  exact ⟨i b,Ideal.mem_map_of_mem _ hb,e b⟩

end
end PhaseTwo.OrbitField
