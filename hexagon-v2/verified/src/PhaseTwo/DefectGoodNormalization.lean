import PhaseTwo.DefectGoodModel

/-!
# Birationality by comparing the two differential ranks

For an orbit row the original middle algebra maps onto the infinitesimal
invariants of the normal model. The two middle extensions have the same
degree because the orbit kernels coincide. Cancelling that degree proves
birationality. Finiteness follows by inclusion in the full reduced cover.
-/

namespace PhaseTwo.DefectGood
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.TheoremD
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A B E : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] [CommRing B] [Algebra K B]
    [CommRing E] [Algebra K E] {G : AffineGroup K A}
    {X : G.AlgebraAction B} {y : B →ₐ[K] K} {f : E →ₐ[K] X.firstInvariants}
    {F : G.Flag} {D : ℕ}

theorem model_squares (s : G.Smooth) (h : X.OrbitBounds y f) :
    Local.Squares (inclusion X y s).toRingHom := by
  intro a
  obtain ⟨b,hb⟩ := (AlgHom.mem_range _).mp (h.lower a.val a.property.1)
  exact ⟨OrbitRow.middle f b,Subtype.ext hb⟩

theorem model_finite [Algebra.FiniteType K B] (s : G.Smooth) (h : X.OrbitRow y f F D) :
    (inclusion X y s).toRingHom.Finite := by
  let := Algebra.FiniteType.isNoetherianRing K B
  have hle : model X y ≤ X.reducedRight y := by
    rw [h.right_eq]
    exact fun _ ha => ha.1
  let j := Subalgebra.inclusion hle
  exact Normalization.finite_of_injection (g := j.toRingHom) (h.finite_upper s)
    (Subalgebra.inclusion_injective hle)

theorem model_invariants [IsDomain A] (s : G.Smooth) (h : X.OrbitBounds y f)
    (a : model X y) :
    a ∈ Set.range ((inclusion X y s).toRingHom.comp (OrbitRow.middle f).toRingHom) ↔
      a ∈ (modelAction X y s).lieInvariants := by
  rw [← first_eq_lie]
  constructor
  · rintro ⟨b,rfl⟩
    exact Equivariant.on_first (inclusion_equivariant X y s) (f b).property
  intro ha
  have hs := (modelAction X y s).orbitAt_square (modelPoint X y) s ha
  have horb : (modelAction X y s).orbitAt (modelPoint X y) = (model X y).val :=
    stationary_orbit s _ _
  rw [horb] at hs
  obtain ⟨u,hu⟩ := (mem_squares_iff (K := K) _).mp hs
  have hu' : u ∈ G.rightInvariants (X.stabilizer y) := by
    let := G.coordinate_char
    intro g hg
    apply frobenius_inj A 2
    change G.rightPull g u ^ 2 = u ^ 2
    rw [← map_pow,hu]
    exact a.property.1 g hg
  obtain ⟨b,hb⟩ := (AlgHom.mem_range _).mp (h.lower u hu')
  exact ⟨b,Subtype.ext (hb.trans hu)⟩

theorem model_degree [IsDomain A] [IsDomain B] [IsDomain E]
    (s : G.Smooth) (h : X.OrbitRow y f F D)
    (hi : Function.Injective (inclusion X y s)) :
    Degree.degree (inclusion X y s).toRingHom hi = 1 := by
  have dense : ∀ a, (∀ g : G.Point K,
      g.eval ((modelAction X y s).orbitAt (modelPoint X y) a) = 0) → a = 0 := by
    intro a ha
    have horb : (modelAction X y s).orbitAt (modelPoint X y) = (model X y).val :=
      stationary_orbit s _ _
    rw [horb] at ha
    exact Subtype.ext (G.separating_of_smooth s fun g => (ha g).trans (map_zero g.eval).symm)
  have he := (modelAction X y s).dense_degree (modelPoint X y)
    ((inclusion X y s).toRingHom.comp (OrbitRow.middle f).toRingHom)
    (hi.comp h.middle_injective) (model_invariants s h.bounds) dense
  rw [model_rank] at he
  apply Nat.eq_of_mul_eq_mul_left
    (show 0 < Degree.degree (OrbitRow.middle f).toRingHom h.middle_injective by
      rw [h.middle_degree s]; exact Nat.pow_pos (by decide))
  rw [Degree.degree_comp,mul_one,he,h.middle_degree s]

theorem model_normalizes [Algebra.FiniteType K B] (red : G.Reductive)
    (h : X.OrbitRow y f F D) :
    Normalizes X (modelAction X y red.smooth) (inclusion X y red.smooth) := by
  let := red.domain
  let := red.normal
  let := h.domain
  let := h.bounds.domain
  have hi : Function.Injective (inclusion X y red.smooth) :=
    fun _ _ he => h.locus_embedding (congrArg Subtype.val he)
  exact ⟨h.domain,inferInstance,stationary_normal _ _,hi,inclusion_equivariant _ _ _,
    model_finite red.smooth h,model_squares red.smooth h.bounds,
    (Degree.degree_one_iff _ hi).mp (model_degree red.smooth h hi)⟩

end
end PhaseTwo.DefectGood
