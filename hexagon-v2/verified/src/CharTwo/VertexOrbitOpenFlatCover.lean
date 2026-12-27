import CharTwo.VertexOrbitOpenFlatLocal
import CharTwo.VertexOrbitOpenCover

/-!
# Global flatness and purity on the open image

We detect vanishing on a principal cover by the radical of an
annihilator ideal. Tensoring an injection with the source remains
injective by checking this on each free chart. The unit map into
the tensor product detects every vector whose support is covered
by those charts.
-/
namespace CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
open Module
open scoped TensorProduct

theorem Covers.vanish {i : B →ₐ[K] A} {U : Set B} (h : Covers i U)
    {M : Type} [AddCommGroup M] [Module A M] (x : M)
    (hx : ∀ s ∈ U, ∃ n : ℕ, (i s)^n • x = 0) : x = 0 := by
  let J : Ideal A := (LinearMap.toSpanSingleton A M x).ker
  have he : Ideal.span (i '' U) ≤ J.radical := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨s,hs,rfl⟩
    obtain ⟨n,hn⟩ := hx s hs
    exact ⟨n,LinearMap.mem_ker.mpr hn⟩
  unfold Covers at h
  rw [h] at he
  obtain ⟨n,hn⟩ := he (show (1 : A) ∈ (⊤ : Ideal A) from trivial)
  have hz : (1 : A)^n • x = 0 := LinearMap.mem_ker.mp hn
  rwa [one_pow,one_smul] at hz

theorem FreeOn.faithful [IsDomain A] {i : B →ₐ[K] A} {s : B} (h : FreeOn i s)
    (hs : i s ≠ 0) : FaithfullyFlat (away i s) := by
  let := (away i s).toAlgebra
  let : Free (Localization.Away s) (Localization.Away (i s)) := h
  let := IsLocalization.Away.isDomain (Localization.Away (i s)) hs
  exact faithful_of_free

theorem FreeOn.fppf [IsDomain A] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {i : B →ₐ[K] A} {s : B} (h : FreeOn i s) (hs : i s ≠ 0) : Fppf (away i s) :=
  ⟨h.faithful hs,away_presented i s⟩

def FlatMap (i : B →ₐ[K] A) : Prop := letI := i.toAlgebra; Flat B A

theorem flat_of_cover {i : B →ₐ[K] A} (h : Covers i (charts i)) : FlatMap i := by
  let := i.toAlgebra
  intro M N _ _ _ _ f hf
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply h.vanish x
  intro s hs
  let R := Localization.Away s
  let T := Localization.Away (i s)
  let := (away i s).toAlgebra
  let : IsScalarTower B A T := inferInstance
  let : IsScalarTower B R T := IsScalarTower.of_algebraMap_eq (R := B) (S := R) (A := T)
    (fun b => (away_apply i s b).symm)
  let : Free R T := hs.2
  have ht : Flat B T := Flat.trans (S := R) (flat_localization (Submonoid.powers s)) flat_of_free
  exact local_kernel (s := i s) ht f hf hx

theorem chart_pure [IsDomain A] {i : B →ₐ[K] A} {s : B} (hs : FreeOn i s) (hn : i s ≠ 0) :
    letI := i.toAlgebra
    ∀ {M : Type} [AddCommGroup M] [Module B M] (x : M), (1 : A) ⊗ₜ[B] x = 0 →
      ∃ n : ℕ, s^n • x = 0 := by
  let := i.toAlgebra
  intro M _ _ x hx
  let R := Localization.Away s
  let T := Localization.Away (i s)
  let := (away i s).toAlgebra
  let : IsScalarTower B A T := inferInstance
  let : IsScalarTower B R T := IsScalarTower.of_algebraMap_eq (R := B) (S := R) (A := T)
    (fun b => (away_apply i s b).symm)
  have ht : Faithful R T := hs.faithful hn
  have he := congrArg ((IsScalarTower.toAlgHom B A T).toLinearMap.rTensor M) hx
  rw [LinearMap.rTensor_tmul,AlgHom.toLinearMap_apply,map_one,map_zero] at he
  apply local_zero (S := R)
  refine (Pure.preimage ht.pure (x := x) (y := 0) ?_).trans (by rw [TensorProduct.tmul_zero])
  rw [he,TensorProduct.tmul_zero]

end
end CharTwo.OrbitOpen
