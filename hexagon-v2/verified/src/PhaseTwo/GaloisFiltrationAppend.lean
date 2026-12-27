import PhaseTwo.GaloisFiltrationFactor

/-! # Appending a factor after a complementary submodule -/

noncomputable section
namespace PhaseTwo.GaloisFiltration
open CharTwo CharTwo.AffineGroup HeightKernel
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 580000

variable {K A M N : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {H : AffineGroup K A} {V : H.Representation M} {W : H.Representation N}
    {B : Submodule K N} {P Q T : Submodule K M}

theorem stable_bot (V : H.Representation M) : V.CoeffStable ⊥ := by
  intro u x hx
  rw [(Submodule.mem_bot K).mp hx,map_zero]
  exact Submodule.zero_mem _

theorem stable_sup (ht : V.CoeffStable T) (hq : V.CoeffStable Q) :
    V.CoeffStable (T ⊔ Q) := by
  rintro u x hx
  obtain ⟨t,ht',q,hq',rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,ht u t ht',_,hq u q hq',rfl⟩

theorem Factor.quotient_mk (f : Factor V W P Q B) (x : Q) :
    f.quotient (Submodule.Quotient.mk x) = f.map x := rfl

open GroundFiltration
variable (π : M →ₗ[K] M) (ht : V.CoeffStable T) (hz : T ≤ LinearMap.ker π)
    (hq : ∀ x ∈ Q, π x = x)
include ht hz hq

theorem project_action (h : V.CoeffStable Q) {x : M} (hx : x ∈ T ⊔ Q)
    (u : H.Dual) : π (V.action u x) = V.action u (π x) := by
  obtain ⟨t,ht',q,hq',rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add,map_add,map_add,LinearMap.mem_ker.mp (hz (ht u _ ht')),
    LinearMap.mem_ker.mp (hz ht'),hq _ (h u _ hq'),hq _ hq',zero_add,zero_add]

def Factor.append (f : Factor V W P Q B) : Factor V W (T ⊔ P) (T ⊔ Q) B where
  le := sup_le_sup_left f.le _
  stable := stable_sup ht f.stable
  map := f.map.comp ((π.comp (T ⊔ Q : Submodule K M).subtype).codRestrict Q
    fun x => projects π hz hq x.property)
  onto := by
    intro z
    obtain ⟨x,rfl⟩ := f.onto z
    refine ⟨⟨x.val,show x.val ∈ T ⊔ Q from (le_sup_right : Q ≤ T ⊔ Q) x.property⟩,?_⟩
    exact congrArg f.map (Subtype.ext (hq x.val x.property))
  ker x := (f.ker _).trans (projection_mem π hz hq f.le x.property)
  act u x := by
    let y := (⟨π x.val,projects π hz hq x.property⟩ : Q)
    refine Eq.trans ?_ (f.act u y)
    exact congrArg (fun z : Q => (f.map z).val)
      (Subtype.ext (project_action π ht hz hq f.stable x.property u))

end PhaseTwo.GaloisFiltration
