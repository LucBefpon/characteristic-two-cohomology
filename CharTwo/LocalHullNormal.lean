import CharTwo.LocalHullSpecialization

/-!
# Normal subgroups and specialization

Each rational specialization of an element of a geometric normal
unipotent subgroup lies in an actual normal unipotent subgroup of
the rational points. One uses the coefficient algebra of the one
element and both the embedding and the specialization of that algebra.
-/
namespace CharTwo.AffineGroup.Hull
noncomputable section
set_option autoImplicit false
variable {K L A : Type} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {x : G.Point K} {u : G.Point L} {U : Subgroup (G.Point L)}

theorem Specializes.subgroup (h : Specializes u x) (hu : u ∈ U) (hn : U.Normal)
    (hp : G.Unipotent U) :
    ∃ H : Subgroup (G.Point K), H.Normal ∧ G.Unipotent H ∧ x ∈ H := by
  let J := u.eval.range
  let P : G.Point J := ⟨u.eval.rangeRestrict⟩
  have hk : RingHom.ker u.eval.rangeRestrict.toRingHom ≤ RingHom.ker x.eval.toRingHom := by
    intro a ha
    exact h (show u.eval a = 0 from congrArg Subtype.val (show u.eval.rangeRestrict a = 0 from ha))
  let f : J →ₐ[K] K := u.eval.rangeRestrict.liftOfSurjective u.eval.rangeRestrict_surjective x.eval hk
  have hf : Function.Surjective (Point.extend (G := G) f) :=
    fun y => ⟨base J y,by rw [extend_base];rfl⟩
  let N := U.comap (Point.extend J.val)
  let H := N.map (Point.extend f)
  refine ⟨H,(hn.comap _).map _ hf,?_,P,show Point.extend J.val P ∈ U from hu,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨n,he⟩ := hp (Point.extend J.val y) hy
    refine ⟨n,?_⟩
    have h₀ : y^(2^n : ℕ) = 1 := by
      apply Point.ext
      apply AlgHom.ext
      intro a
      apply Subtype.ext
      change (Point.extend J.val (y^(2^n : ℕ))).eval a = (Point.extend J.val 1).eval a
      rw [map_pow,he,map_one]
    rw [← map_pow,h₀,map_one]
  · exact Point.ext (AlgHom.ext (fun a =>
      AlgHom.liftOfSurjective_apply _ u.eval.rangeRestrict_surjective x.eval hk a))

theorem one_specializes : Specializes (1 : G.Point L) (1 : G.Point K) := by
  intro a ha
  rw [RingHom.mem_ker,Point.one_eval,Algebra.algebraMap_self_apply]
  rw [RingHom.mem_ker,Point.one_eval] at ha
  exact (algebraMap K L).injective (ha.trans (map_zero _).symm)

theorem trivial_of_specializations [IsAlgClosed K] [Algebra.FiniteType K A]
    (h : ∀ x ∈ specializations (U : Set (G.Point L)), x = 1) : U = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro u hu
  apply Point.ext
  apply AlgHom.ext
  intro a
  rw [Point.one_eval,← u.eval.commutes,← sub_eq_zero,← map_sub]
  apply test_specializations
  intro x hx
  rw [h x ⟨u,hu,hx⟩,map_sub,Point.one_eval,AlgHom.commutes,sub_self]

end
end CharTwo.AffineGroup.Hull
