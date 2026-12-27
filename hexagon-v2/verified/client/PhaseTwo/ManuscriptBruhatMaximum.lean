import PhaseTwo.RepDensity

/-!
# Open labels dominate their Weyl conjugates in geometric Bruhat order

For the observation following Corollary 9.3, we use containment in
the Zariski closure of a Borel double coset as the order definition.
-/
namespace PhaseTwo.ManuscriptOrbit
noncomputable section

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag PhaseTwo.Rep
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {v w : F.P ≃ₗ[ℤ] F.P} {n g : G.Point K}

def doubleCell (F : G.Flag) (w : F.P ≃ₗ[ℤ] F.P) : Set (G.Point K) :=
  {x | ∃ n : G.Point K, F.Implements n w.toLinearMap ∧
    ∃ b ∈ F.plus, ∃ c ∈ F.plus, x = b * n * c}

def BruhatLE (F : G.Flag) (v w : F.P ≃ₗ[ℤ] F.P) : Prop :=
  ∀ a : A, (∀ x ∈ doubleCell F w, x.eval a = 0) →
    ∀ x ∈ doubleCell F v, x.eval a = 0

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem open_maximum (red : G.Reductive) (d : F.Data)
    (hn : F.Implements n w.toLinearMap) (ho : OpenAt F n)
    (hg : F.Implements g v.toLinearMap) :
    BruhatLE F (v * w * v⁻¹) w := by
  have h : F.Implements (g*n*g⁻¹) (v*w*v⁻¹).toLinearMap := (hg.mul hn).mul hg.inv_equiv
  intro a ha x hx
  obtain ⟨m,hm,b,hb,c,hc,rfl⟩ := hx
  let t := m * (g*n*g⁻¹)⁻¹
  have ht : t ∈ F.plus := F.torus_plus (normalizer_compare red d hm h)
  let f := G.regularL (b*t)⁻¹ (G.regularR c a)
  have he (z : G.Point K) : z.eval f = (b*t*z*c).eval a := by
    rw [← G.regular_apply]
    unfold f
    rw [G.regular_left,inv_inv,G.regular_right,G.regular_apply]
  have hz (u : G.Point K) (hu : u ∈ F.plus) : (u*n*u⁻¹).eval f = 0 := by
    rw [he]
    exact ha _ ⟨n,hn,_,F.plus.mul_mem (F.plus.mul_mem hb ht) hu,_,
      F.plus.mul_mem (F.plus.inv_mem hu) hc,by simp only [mul_assoc]⟩
  have he' := group_borel_dense red ho f hz g
  rw [he, mul_assoc b t,show t * (g*n*g⁻¹) = m from inv_mul_cancel_right _ _] at he'
  exact he'

end
end PhaseTwo.ManuscriptOrbit
