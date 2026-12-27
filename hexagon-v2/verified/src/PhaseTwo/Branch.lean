import PhaseTwo.BranchUnique

/-!
# Restricting a pointed étale chart to a full-dimensional closed model

The surjections specify closed subschemes in the original target and
chart. The sole condition on the square is containment. Equality near
the marked point follows from dimension and the invariant-ring test.
-/
namespace PhaseTwo.Branch
open CharTwo CharTwo.Local CharTwo.OrbitOpen PhaseTwo.Multiplicity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K R B : Type} [Field K] [CommRing R] [CommRing B] [Algebra K R] [Algebra K B]

variable {A C : Type} [CommRing A] [Algebra K A] [CommRing C] [Algebra K C]
    {f : A →ₐ[K] B} {p : A →ₐ[K] R} {g : B →ₐ[K] C} {i : R →ₐ[K] C} {w : C →ₐ[K] K}
    [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K R] [Algebra.FiniteType K B]
    [Algebra.FiniteType K C] [IsDomain R] [IsDomain C]

theorem jet_quotient {j : R →ₐ[K] B} (hj : JetAt j (w.comp g))
    (hg : Function.Surjective g) (hd : ringKrullDim R ≤ ringKrullDim C) (hr : Detects R) :
    JetAt (g.comp j) w := by
  let := Algebra.FiniteType.isNoetherianRing K B
  refine Rep.jet_reduced_near (p := AlgHom.id K R) hj rfl Function.surjective_id hg ?_
  intro a ha
  obtain ⟨t,ht,he⟩ := (kernel_vanish hj hg hd hr ha).factor
  exact ⟨t,ht.symm ▸ one_ne_zero,by rw [he]; exact Submodule.zero_mem _⟩

theorem jet_restrict (hf : JetAt f (w.comp g)) (he : g.comp f = i.comp p)
    (hp : Function.Surjective p) (hg : Function.Surjective g)
    (hd : ringKrullDim R ≤ ringKrullDim C) (hr : Detects R) : JetAt i w := by
  let I := (RingHom.ker p).map f
  let q := Ideal.Quotient.mkₐ K I
  have hq : Function.Surjective q := Ideal.Quotient.mkₐ_surjective _ _
  have hk : I ≤ RingHom.ker g := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change (g.comp f) a = 0
    rw [he,AlgHom.comp_apply,RingHom.mem_ker.mp ha,map_zero]
  let g' := Ideal.Quotient.liftₐ I g hk
  have hg' : Function.Surjective g' := by
    intro c
    obtain ⟨b,rfl⟩ := hg c
    exact ⟨q b,rfl⟩
  have hkp : RingHom.ker p ≤ RingHom.ker (q.comp f) := by
    intro a ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem f ha)
  let j := AlgHom.liftOfSurjective p hp (q.comp f) hkp
  have hj : j.comp p = q.comp f := AlgHom.liftOfSurjective_comp p hp _ hkp
  have hij : g'.comp j = i := by
    apply AlgHom.ext
    intro r
    obtain ⟨a,rfl⟩ := hp r
    change g' ((j.comp p) a) = (i.comp p) a
    rw [hj,← he]
    rfl
  have hjet : JetAt j (w.comp g') := by
    refine Rep.jet_reduced (u := w.comp g') (q := q) hf hj.symm hp hq ?_
    intro b hb
    exact Ideal.le_radical (Ideal.Quotient.eq_zero_iff_mem.mp hb)
  rw [← hij]
  exact jet_quotient hjet hg' hd hr

theorem jet_restrict_of_injective (hf : JetAt f (w.comp g)) (he : g.comp f = i.comp p)
    (hp : Function.Surjective p) (hg : Function.Surjective g) (hi : Function.Injective i)
    (hr : Detects R) : JetAt i w :=
  jet_restrict hf he hp hg (dim_mono hi) hr

theorem jet_restrict_of_strong {N : Type} [CommRing N] (j : N →+* R)
    (hj : Function.Injective j) (hs : ∀ x : R, ∃ y, j y = x^2) (h : StronglyFRegular N)
    (hf : JetAt f (w.comp g)) (he : g.comp f = i.comp p)
    (hp : Function.Surjective p) (hg : Function.Surjective g)
    (hd : ringKrullDim R ≤ ringKrullDim C) : JetAt i w := by
  let := CharP.of_ringHom_of_ne_zero (algebraMap K R) 2 (by decide)
  exact jet_restrict hf he hp hg hd (detects_of_strong j hj hs h)

end
end PhaseTwo.Branch

