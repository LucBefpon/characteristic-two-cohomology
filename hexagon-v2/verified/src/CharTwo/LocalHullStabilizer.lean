import CharTwo.LocalRootReductive

/-!
# Closed stabilizers and products

The equations used here cut out centralizers and translation
stabilizers on ground-field points. Products with a normalized
connected closed subgroup are again closed connected subgroups.
-/
namespace CharTwo.AffineGroup.Hull
noncomputable section
set_option autoImplicit false
open scoped Pointwise
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {H J : Subgroup (G.Point K)}

theorem minimal (hJ : G.Closed (J : Set (G.Point K))) (h : H ≤ J) : closure H ≤ J :=
  subset H hJ h

theorem closed_eq (S : Subgroup (G.Point K))
    (h : ∀ g, g ∉ S → ∃ a : A, g.eval a ≠ 0 ∧ ∀ x ∈ S, x.eval a = 0) :
    G.Closed (S : Set (G.Point K)) := by
  intro g hg
  obtain ⟨a,hn,he⟩ := h g hg
  exact ⟨fun x => x.eval a,⟨1,fun _ => a,fun _ => 1,fun _ => by simp⟩,hn,he⟩

theorem centralizer_closed (V : Set (G.Point K)) :
    G.Closed (Subgroup.centralizer V : Set (G.Point K)) := by
  apply closed_eq
  intro g hg
  rw [Subgroup.mem_centralizer_iff] at hg
  push Not at hg
  obtain ⟨x,hx,hn⟩ := hg
  obtain ⟨a,ha⟩ : ∃ a, (x*g).eval a ≠ (g*x).eval a := by
    by_contra! h
    exact hn (Point.ext (AlgHom.ext h))
  have he (y : G.Point K) : y.eval (G.regularL x⁻¹ a - G.regularR x a) =
      (x*y).eval a - (y*x).eval a := by
    rw [map_sub,← G.regular_apply,← G.regular_apply (G.regularR _ _),G.regular_left,
      G.regular_right,inv_inv]
    rfl
  exact ⟨_,by rw [he];exact sub_ne_zero.mpr ha,fun y hy => by
    rw [he,Subgroup.mem_centralizer_iff.mp hy x hx,sub_self]⟩

def stabilizer (G : AffineGroup K A) (c : A) : Subgroup (G.Point K) where
  carrier := {x | ∀ y : G.Point K, (y*x).eval c = y.eval c}
  one_mem' := fun _ => by rw [mul_one]
  mul_mem' hx hy y := by rw [← mul_assoc,hy,hx]
  inv_mem' := by
    intro x hx y
    have he := hx (y*x⁻¹)
    rw [inv_mul_cancel_right] at he
    exact he.symm

theorem mem_stabilizer {c : A} {x : G.Point K} (h : G.regularR x c = c) :
    x ∈ stabilizer G c := by
  intro y
  change G.regular c (y*x) = G.regular c y
  rw [← G.regular_right,h]

theorem stabilizer_closed (G : AffineGroup K A) (c : A) :
    G.Closed (stabilizer G c : Set (G.Point K)) := by
  apply closed_eq
  intro g hg
  change ¬∀ y : G.Point K, (y*g).eval c = y.eval c at hg
  push Not at hg
  obtain ⟨y,hy⟩ := hg
  have he (x : G.Point K) : x.eval (G.regularL y⁻¹ c - algebraMap K A (y.eval c)) =
      (y*x).eval c - y.eval c := by
    rw [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,← G.regular_apply,G.regular_left,inv_inv]
    rfl
  exact ⟨_,by rw [he];exact sub_ne_zero.mpr hy,fun x hx => by rw [he,hx y,sub_self]⟩

def Normalizes (H J : Subgroup (G.Point K)) : Prop := ∀ x ∈ H, ∀ y ∈ J, x*y*x⁻¹ ∈ J

theorem Normalizes.product (h : Normalizes H J) :
    ((H ⊔ J : Subgroup (G.Point K)) : Set (G.Point K)) =
    (H : Set (G.Point K)) * (J : Set (G.Point K)) := by
  let D : Subgroup (G.Point K) := {
    carrier := (H : Set (G.Point K)) * (J : Set (G.Point K))
    one_mem' := ⟨1,H.one_mem,1,J.one_mem,one_mul _⟩
    mul_mem' := by
      rintro _ _ ⟨a,ha,b,hb,rfl⟩ ⟨x,hx,y,hy,rfl⟩
      exact ⟨a*x,H.mul_mem ha hx,_,J.mul_mem (h _ (H.inv_mem hx) b hb) hy,
        by simp only [inv_inv,mul_assoc,mul_inv_cancel_left]⟩
    inv_mem' := by
      rintro _ ⟨a,ha,b,hb,rfl⟩
      exact ⟨a⁻¹,H.inv_mem ha,_,h _ ha _ (J.inv_mem hb),by
        simp only [mul_inv_rev,mul_assoc,inv_mul_cancel_left]⟩ }
  have he : H ⊔ J = D := by
    apply le_antisymm
    · exact sup_le (fun x hx => ⟨x,hx,1,J.one_mem,mul_one _⟩)
        (fun y hy => ⟨1,H.one_mem,y,hy,one_mul _⟩)
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact (H ⊔ J).mul_mem ((show H ≤ H ⊔ J from le_sup_left) hx)
      ((show J ≤ H ⊔ J from le_sup_right) hy)
  rw [he]
  rfl

theorem Normalizes.closed_sup [IsAlgClosed K] [Algebra.FiniteType K A] (h : Normalizes H J)
    (hh : G.Closed (H : Set (G.Point K))) (hc : G.Connected (H : Set (G.Point K)))
    (hj : G.Closed (J : Set (G.Point K))) (hk : G.Connected (J : Set (G.Point K))) :
    G.Closed ((H ⊔ J : Subgroup (G.Point K)) : Set (G.Point K)) := by
  apply closed_of_parametrized _ (connected_sup hc hk)
  rw [h.product]
  exact hh.parametrized.mul hj.parametrized

end
end CharTwo.AffineGroup.Hull
