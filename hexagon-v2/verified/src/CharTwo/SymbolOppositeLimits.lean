import CharTwo.SymbolDominance

/-!
# Opposite cocharacter limits

A function admitting limits in both directions is constant along
its cocharacter orbit. Applied to two factorizations this determines
their factors fixed by the cocharacter.
-/
namespace CharTwo.AffineGroup.Flag
open CharTwo.Lattice Polynomial Algebra.TensorProduct
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {η : F.Y} {x y u v : G.Point K}

def HasLimit (F : G.Flag) (η : F.Y) (x y : G.Point K) : Prop :=
  ∀ a : A, ∃ p : K[X], p.eval 0 = y.eval a ∧ ∀ z : Kˣ, p.eval (z : K) =
    (F.T.τ (cocharacter η z) * x * (F.T.τ (cocharacter η z))⁻¹).eval a

def LineFixed (F : G.Flag) (η : F.Y) (x : G.Point K) : Prop :=
  ∀ z : Kˣ, F.T.τ (cocharacter η z) * x * (F.T.τ (cocharacter η z))⁻¹ = x

theorem Contracts.limit (h : F.Contracts η x) : F.HasLimit η x 1 := by
  intro a
  rw [Point.one_eval,Algebra.algebraMap_self_apply]
  exact h a

theorem LineFixed.limit (h : F.LineFixed η x) : F.HasLimit η x x :=
  fun a => ⟨C (x.eval a),eval_C,fun _ => by rw [eval_C,h]⟩

theorem cocharacter_neg_inv (η : Lattice F.rank) (z : Kˣ) :
    cocharacter (-η) z⁻¹ = cocharacter η z := by
  funext i
  rw [cocharacter,cocharacter,Pi.neg_apply,inv_zpow,zpow_neg,inv_inv]

theorem LineFixed.neg (h : F.LineFixed η x) : F.LineFixed (-η) x := by
  intro z
  have he := cocharacter_neg_inv (F := F) η z⁻¹
  rw [inv_inv] at he
  rw [he,h]

theorem HasLimit.inv (h : F.HasLimit η x y) : F.HasLimit η x⁻¹ y⁻¹ := by
  intro a
  obtain ⟨p,hp,he⟩ := h (G.σ a)
  refine ⟨p,by rw [Point.inv_eval,hp],fun z => ?_⟩
  rw [he,← Point.inv_eval,mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc]

theorem HasLimit.mul (h : F.HasLimit η x y) (k : F.HasLimit η u v) :
    F.HasLimit η (x*u) (y*v) := by
  intro a
  let t (z : Kˣ) := F.T.τ (cocharacter η z)
  have he : ∀ s : A ⊗[K] A, ∃ p : K[X], p.eval 0 = productMap y.eval v.eval s ∧
      ∀ z : Kˣ, p.eval (z : K) =
        productMap (t z*x*(t z)⁻¹).eval (t z*u*(t z)⁻¹).eval s := by
    intro s
    induction s using TensorProduct.inductionOn with
    | add b c hb hc =>
      obtain ⟨p,hp,ep⟩ := hb
      obtain ⟨q,hq,eq⟩ := hc
      exact ⟨p+q,by rw [eval_add,hp,hq,map_add],fun z => by rw [eval_add,ep,eq,map_add]⟩
    | tmul b c =>
      obtain ⟨p,hp,ep⟩ := h b
      obtain ⟨q,hq,eq⟩ := k c
      exact ⟨p*q,by rw [eval_mul,hp,hq,productMap_apply_tmul],
        fun z => by rw [eval_mul,ep,eq,productMap_apply_tmul]⟩
  obtain ⟨p,hp,ep⟩ := he (G.Δ a)
  refine ⟨p,hp,fun z => ?_⟩
  rw [ep,← Point.mul_eval]
  change (t z*x*(t z)⁻¹*(t z*u*(t z)⁻¹)).eval a = (t z*(x*u)*(t z)⁻¹).eval a
  simp only [mul_assoc,inv_mul_cancel_left]

variable [Infinite K]

theorem HasLimit.constant (h : F.HasLimit η x y) (k : F.HasLimit (-η) x v) : x = y := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  obtain ⟨p,hp,ep⟩ := h a
  obtain ⟨q,_,eq⟩ := k a
  have hn : p.natDegree = 0 := by
    by_cases hz : p = 0
    · rw [hz,natDegree_zero]
    have hd := poly_reciprocal_degree (m := 0) (q := q) hz (fun z => by
      rw [ep,eq,cocharacter_neg_inv (F := F),zpow_zero,Units.val_one,one_mul])
    omega
  have he := ep 1
  rw [show cocharacter η (1 : Kˣ) = 1 from funext fun _ => one_zpow _,map_one,one_mul,
    inv_one,mul_one] at he
  rw [← he,← hp,eq_C_of_natDegree_eq_zero hn,eval_C,eval_C]

theorem HasLimit.opposite (h : F.HasLimit η x y) (k : F.HasLimit (-η) x v) : y = v :=
  (h.constant k).symm.trans (k.constant (by rw [neg_neg];exact h))

theorem LineFixed.compare {g l m u₁ u₂ v₁ v₂ : G.Point K}
    (hg : F.LineFixed η g) (hl : F.LineFixed η l) (hm : F.LineFixed η m)
    (h₁ : F.Contracts η u₁) (h₂ : F.Contracts η u₂)
    (k₁ : F.Contracts (-η) v₁) (k₂ : F.Contracts (-η) v₂)
    (he : u₁*l*v₁ = g*(u₂*m*v₂)) : g = l*m⁻¹ := by
  have h := (h₁.limit.inv.mul hg.limit).mul h₂.limit
  have k := ((hl.neg.limit.mul k₁.limit).mul k₂.limit.inv).mul hm.neg.limit.inv
  have hz := congrArg (fun x => u₁⁻¹*x*v₂⁻¹*m⁻¹) he
  simp only [mul_assoc,inv_mul_cancel_left,mul_inv_cancel,mul_one] at hz h k
  rw [← hz] at h
  simpa only [inv_one,mul_one,one_mul] using h.opposite k

end
end CharTwo.AffineGroup.Flag
