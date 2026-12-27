import PhaseTwo.MultiplicityLocalDimension

/-!
# The three vertex invariants are invariant under étale localization
-/
namespace PhaseTwo.Multiplicity
open CharTwo CharTwo.Symbol Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R B : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing B] [Algebra K B]

open CharTwo.AffineGroup.OrbitRank
variable {x : R →ₐ[K] K} {y : B →ₐ[K] K} {f : R →ₐ[K] B}


structure EqualAt (x : R →ₐ[K] K) (y : B →ₐ[K] K) : Prop where
  cone : Nonempty (reducedAt x ≃ₐ[K] reducedAt y)
  dimension : finrank K (tangentSpace x) = finrank K (tangentSpace y)
  samuel : multiplicity K (RingHom.ker x) = multiplicity K (RingHom.ker y)

theorem EqualAt.refl (x : R →ₐ[K] K) : EqualAt x x := ⟨⟨AlgEquiv.refl⟩,rfl,rfl⟩

theorem EqualAt.symm (h : EqualAt x y) : EqualAt y x :=
  ⟨h.cone.map AlgEquiv.symm,h.dimension.symm,h.samuel.symm⟩

theorem EqualAt.trans {C : Type} [CommRing C] [Algebra K C] {z : C →ₐ[K] K}
    (h : EqualAt x y) (h' : EqualAt y z) : EqualAt x z := by
  obtain ⟨e⟩ := h.cone
  obtain ⟨e'⟩ := h'.cone
  exact ⟨⟨e.trans e'⟩,h.dimension.trans h'.dimension,h.samuel.trans h'.samuel⟩

theorem point_proper (x : R →ₐ[K] K) : RingHom.ker x ≠ ⊤ := by
  intro h
  have he : x 1 = 0 := (Ideal.eq_top_iff_one _).mp h
  exact one_ne_zero ((map_one x).symm.trans he)

theorem JetAt.same_multiplicity [Algebra.FiniteType K R] (h : JetAt f y) :
    multiplicity K (RingHom.ker (y.comp f)) = multiplicity K (RingHom.ker y) := by
  obtain ⟨d,e,he⟩ := (point_rational (y.comp f)).hasMultiplicity (point_proper _)
  have he' : HasMultiplicity K (RingHom.ker y) d e := ⟨he.1,by rw [← h.hilbert]; exact he.2⟩
  exact he.value.trans he'.value.symm

variable [Algebra.FiniteType K R] [Algebra.FiniteType K B]

theorem JetAt.same_dimension (h : JetAt f y) :
    finrank K (tangentSpace (y.comp f)) = finrank K (tangentSpace y) := by
  have he := congrFun h.hilbert 2
  rw [point_hilbert_two,point_hilbert_two] at he
  omega

theorem JetAt.equal (h : JetAt f y) : EqualAt (y.comp f) y :=
  ⟨⟨h.reducedEquiv⟩,h.same_dimension,h.same_multiplicity⟩

theorem LocalIso.equal (h : LocalIso x y) : EqualAt x y := by
  obtain ⟨C,_,_,_,u,f,g,rfl,rfl,hf,hg⟩ := h
  exact hf.equal.trans hg.equal.symm

theorem EqualAt.of_equiv (e : R ≃ₐ[K] B) (he : y.comp e.toAlgHom = x) : EqualAt x y := by
  rw [← he]
  exact (JetAt.of_equiv e y).equal

end
end PhaseTwo.Multiplicity
