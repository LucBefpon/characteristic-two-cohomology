import CharTwo.VertexOrbitOpenCompatible

/-!
# Finite locally free charts of a specified rank

A basis indexed by Fin n witnesses local freeness of rank n. The
square-containment assertion is on localized rings. The universal
homeomorphism assertion is on spectra after every base change.
-/
namespace CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
variable {K A B S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

structure FiniteChart (i : B →ₐ[K] A) (s : B) (n : ℕ) : Prop where
  finite : (away i s).Finite
  fppf : Fppf (away i s)
  free : FreeOn i s
  rank : Degree.rank (away i s) = n
  basis : letI := (away i s).toAlgebra
          Nonempty (Module.Basis (Fin n) (Localization.Away s) (Localization.Away (i s)))
  squares : Local.Squares (away i s)
  radicial : Local.UniversalHomeomorphism (away i s)

variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    [IsDomain A] [IsDomain B] {i : B →ₐ[K] A}

theorem finite_chart (hi : Function.Injective i) (hsq : Local.Squares i.toRingHom)
    {n : ℕ} (hn : 0 < n) (he : Degree.degree i.toRingHom hi = n) {s : B}
    (hs : s ∈ charts i) : FiniteChart i s n := by
  let := (away i s).toAlgebra
  let := IsLocalization.Away.isDomain (Localization.Away s) hs.1
  let : Module.Free (Localization.Away s) (Localization.Away (i s)) := hs.2
  have hd := (away_degree hi hs.1).trans he
  let : Module.Finite (Localization.Away s) (Localization.Away (i s)) :=
    Module.finite_of_finrank_pos (R := Localization.Away s) (M := Localization.Away (i s))
      (hn.trans_eq hd.symm)
  have hs' := away_squares hsq s
  refine ⟨inferInstanceAs (Module.Finite (Localization.Away s) (Localization.Away (i s))),
    FreeOn.fppf hs.2 ((map_ne_zero_iff _ hi).mpr hs.1),hs.2,hd,?_,hs',?_⟩
  · rw [←hd]
    exact ⟨Module.finBasis _ _⟩
  apply hs'.universal (Local.two_zero_ext (CharTwo.add_self_eq_zero (1 : K)) _)
  rw [(RingHom.injective_iff_ker_eq_bot _).mp (away_inj hi hs.1)]
  exact bot_le

end
end CharTwo.OrbitOpen
