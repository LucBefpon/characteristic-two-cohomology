import PhaseTwo.DerivedSmith

/-! Arbitrary nonzero parameters on an independent list of characters. -/
namespace PhaseTwo.OrbitFieldMarkedPair
noncomputable section
open CharTwo CharTwo.Lattice Module
set_option autoImplicit false

theorem prescribe {L I : Type} [Field L] [IsAlgClosed L] {r : ℕ}
    {v : I → CharTwo.Lattice r} (h : LinearIndependent ℤ v) (u : I → Lˣ) :
    ∃ t : TorusPoints L r, ∀ i, character (v i) t = u i := by
  classical
  let N := Submodule.span ℤ (Set.range v)
  let D := Basis.span h
  let f : N →ₗ[ℤ] Additive Lˣ := D.constr ℤ fun i => Additive.ofMul (u i)
  obtain ⟨n,b⟩ := Submodule.smithNormalForm (Pi.basisFun ℤ (Fin r)) N
  have ha (i : Fin n) : b.a i ≠ 0 := by
    intro he
    apply b.bN.ne_zero i
    apply Subtype.ext
    rw [b.snf,he,zero_smul]
    rfl
  choose y hy using fun i => Derived.divisible (ha i) (f (b.bN i))
  let ψ := b.bM.constr ℤ (Function.extend b.f y (fun _ => 0))
  have hψ : ψ.comp N.subtype = f := by
    apply b.bN.ext
    intro i
    change ψ (b.bN i).val = f (b.bN i)
    rw [b.snf,map_smul,Basis.constr_basis,b.f.injective.extend_apply,hy]
  obtain ⟨t,ht⟩ := Derived.monomial_repr ψ
  refine ⟨t,fun i => ?_⟩
  rw [← Derived.monomial_eval,ht]
  have hi := DFunLike.congr_fun hψ (D i)
  change ψ (D i).val = _ at hi
  rw [show (D i).val = v i from Basis.coe_span_apply _ _, show f (D i) = Additive.ofMul (u i)
    from D.constr_basis ℤ _ _] at hi
  rw [hi]
  rfl

end
end PhaseTwo.OrbitFieldMarkedPair
