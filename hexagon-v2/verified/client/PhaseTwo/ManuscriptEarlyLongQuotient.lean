import PhaseTwo.ManuscriptEarlyBarComparison

/-! # Restricted structure on the quotient and the extra lines -/

namespace PhaseTwo.Manuscript.Long
noncomputable section
open CharTwo CharTwo.G2SL4
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K L E : Type} [Field K] [CharP K 2] [AddCommGroup L] [Module K L]
    [AddCommGroup E] [Module K E]

/-- The central quotient in (5.1). This extends the construction in
`CharTwo.G2SL4.RestrictedLie.quotientCentralToral` to the full defect subspace. -/
def centralQuotient (RL : RestrictedLie K L) (Z : Submodule K L)
    (hbr_left : ∀ v ∈ Z, ∀ y, RL.bracket v y = 0)
    (hsq : ∀ v ∈ Z, RL.rsq v ∈ Z) : RestrictedLie K (L ⧸ Z) :=
  let q : L →ₗ[K] L ⧸ Z := Submodule.mkQ Z
  have hbr_right : ∀ x, ∀ v ∈ Z, RL.bracket x v = 0 := fun x v hv => by
    rw [RL.bracket_comm]; exact hbr_left v hv x
  let qBracket : (L ⧸ Z) →ₗ[K] (L ⧸ Z) →ₗ[K] (L ⧸ Z) :=
    Submodule.liftQ Z
      { toFun := fun x => Submodule.liftQ Z (q.comp (RL.bracket x)) (by
          intro v hv
          rw [LinearMap.mem_ker, LinearMap.comp_apply, hbr_right x v hv, map_zero])
        map_add' := fun x y => by
          apply Submodule.linearMap_qext Z
          ext w
          simp [q]
        map_smul' := fun c x => by
          apply Submodule.linearMap_qext Z
          ext w
          simp [q] }
      (by
        intro v hv
        rw [LinearMap.mem_ker]
        apply Submodule.linearMap_qext Z
        ext w
        simp [q, hbr_left v hv w])
  let qRsq : (L ⧸ Z) → (L ⧸ Z) :=
    Quotient.lift (fun x => q (RL.rsq x)) (by
      intro x y hxy
      have hdiff : x - y ∈ Z := (Submodule.quotientRel_def Z).mp hxy
      have hz : q (RL.rsq (x - y)) = 0 := (Submodule.Quotient.mk_eq_zero Z).mpr
        (hsq _ hdiff)
      conv_lhs => rw [← sub_add_cancel x y]
      rw [RL.rsq_add,hbr_left _ hdiff,add_zero,map_add,hz,zero_add])
  { bracket := qBracket
    rsq := qRsq
    bracket_self := fun x => by
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective Z x
      change q (RL.bracket a a) = 0
      rw [RL.bracket_self, map_zero]
    rsq_smul := fun c x => by
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective Z x
      change q (RL.rsq (c • a)) = (c ^ 2) • q (RL.rsq a)
      rw [RL.rsq_smul, map_smul]
    rsq_add := fun x y => by
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective Z x
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective Z y
      change q (RL.rsq (a + b)) = q (RL.rsq a) + q (RL.rsq b) + q (RL.bracket a b)
      rw [RL.rsq_add, map_add, map_add]
    jacobi := fun x y z => by
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective Z x
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective Z y
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective Z z
      change q (RL.bracket a (RL.bracket b c)) + q (RL.bracket b (RL.bracket c a)) +
        q (RL.bracket c (RL.bracket a b)) = 0
      rw [← map_add, ← map_add, RL.jacobi, map_zero]
    ad_rsq := fun x y => by
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective Z x
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective Z y
      change q (RL.bracket (RL.rsq a) b) = q (RL.bracket a (RL.bracket a b))
      rw [RL.ad_rsq] }


/-- The remaining end lines form an abelian factor with zero square. -/
def extraLines (RL : RestrictedLie K L) : RestrictedLie K (L × E) where
  bracket :=
    { toFun := fun x => (LinearMap.inl K L E).comp
        ((RL.bracket x.1).comp (LinearMap.fst K L E))
      map_add' := by intro x y; ext <;> simp
      map_smul' := by intro c x; ext <;> simp }
  rsq x := (RL.rsq x.1,0)
  bracket_self x := Prod.ext (RL.bracket_self x.1) rfl
  rsq_smul c x := Prod.ext (RL.rsq_smul c x.1) (smul_zero _).symm
  rsq_add x y := Prod.ext (RL.rsq_add x.1 y.1) (by change 0 = (0:E)+0+0; rw [zero_add,zero_add])
  jacobi x y z := Prod.ext (RL.jacobi x.1 y.1 z.1)
    (by change 0 + 0 + (0:E) = 0; rw [zero_add,zero_add])
  ad_rsq x y := Prod.ext (RL.ad_rsq x.1 y.1) rfl

end
end PhaseTwo.Manuscript.Long
