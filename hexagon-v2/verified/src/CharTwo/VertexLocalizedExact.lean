import CharTwo.VertexLocalizedInjective

/-!
# Localization preserves short exact sequences

Clear the denominator of a vector in the middle term, then clear
the torsion in the last term to lift it to the first. This argument
works for arbitrary modules and multiplicative sets.
-/

noncomputable section
namespace CharTwo.Vertex.Injective
set_option autoImplicit false

variable {R T M N P X Y Z : Type} [CommRing R] [CommRing T] [Algebra R T] (S : Submonoid R)
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    (f : M →ₗ[R] X) (g : N →ₗ[R] Y) (l : P →ₗ[R] Z)
    [IsLocalizedModule S f] [IsLocalizedModule S g] [IsLocalizedModule S l]
    {i : M →ₗ[R] N} {p : N →ₗ[R] P}

theorem Short.localized_R (h : Short i p) :
    Short (IsLocalizedModule.map S f g i) (IsLocalizedModule.map S g l p) := by
  refine ⟨IsLocalizedModule.map_injective S f g i h.mono,?_,
    IsLocalizedModule.map_surjective S g l p h.epi⟩
  apply SetLike.ext
  intro y
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨⟨m,t⟩,ht⟩ := IsLocalizedModule.surj S f x
    change t.val • x = f m at ht
    apply IsLocalizedModule.smul_injective l t
    change t.val • (_ : Z) = t.val • (0 : Z)
    rw [←map_smul,←map_smul,ht,IsLocalizedModule.map_apply,IsLocalizedModule.map_apply,
      h.zero,map_zero,smul_zero]
  intro hy
  obtain ⟨⟨n,t⟩,ht⟩ := IsLocalizedModule.surj S g y
  change t.val • y = g n at ht
  have he : l (p n) = 0 := by
    rw [←IsLocalizedModule.map_apply S g l,←ht,map_smul,hy,smul_zero]
  obtain ⟨a,ha⟩ := (IsLocalizedModule.eq_zero_iff S l).mp he
  obtain ⟨m,hm⟩ := h.lift (show p (a.val • n) = 0 by rw [map_smul];exact ha)
  let s := a*t
  refine ⟨IsLocalizedModule.mk' f m s,IsLocalizedModule.smul_injective g s ?_⟩
  have hs : s.val • IsLocalizedModule.mk' f m s = f m :=
    (IsLocalizedModule.mk'_smul f s.val m s).symm.trans (IsLocalizedModule.mk'_cancel f m s)
  change s.val • _ = s.val • y
  rw [←map_smul,hs,IsLocalizedModule.map_apply,hm,map_smul,←ht,←mul_smul]
  rfl

variable [IsLocalization S T] [Module T X] [IsScalarTower R T X]
    [Module T Y] [IsScalarTower R T Y] [Module T Z] [IsScalarTower R T Z]

theorem Short.localized (h : Short i p) :
    Short (IsLocalizedModule.mapExtendScalars S f g T i)
      (IsLocalizedModule.mapExtendScalars S g l T p) := by
  have k := h.localized_R S f g l
  exact ⟨k.mono,SetLike.ext fun x => SetLike.ext_iff.mp k.exact x,k.epi⟩

end CharTwo.Vertex.Injective
