import CharTwo.VertexLocalBaer
import CharTwo.VertexInjShift

/-!
# The uniform local criterion for finite self-injective dimension

For any noetherian algebra over a field and any module, a common
injective dimension bound at all maximal ideals is equivalent to the
same global bound. Apply the criterion to the ring as a module over
itself. There is no smoothness or characteristic restriction.
-/

noncomputable section
namespace CharTwo
open Bar Vertex.Injective
set_option autoImplicit false

variable (K : Type) [Field K] {R M : Type} [CommRing R] [Algebra K R]
    [AddCommGroup M] [Module R M] {n : ℕ}

namespace Vertex.Injective

include K in
/-- Enough injectives for all modules over an algebra over a field. -/
theorem embedding :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module R E)
      (i : M →ₗ[R] E), IsInjectiveModule R E ∧ Function.Injective i := by
  let _ : Module K M := Module.compHom M (algebraMap K R)
  let _ : IsScalarTower K R M := IsScalarTower.of_compHom K R M
  let i := Coind.adjoint (A := R) (LinearMap.id : M →ₗ[K] M)
  refine ⟨Coind K R M,inferInstance,inferInstance,i,Coind.injective K R M,?_⟩
  intro x y h
  have e : (1 : R) • x = (1 : R) • y := congrArg (fun z : Coind K R M => z 1) h
  rwa [one_smul,one_smul] at e

def localized_ring (S : Submonoid R) : LocalizedModule S R ≃ₗ[Localization S] Localization S :=
  let e := IsLocalizedModule.iso S (Algebra.linearMap R (Localization S))
  LinearEquiv.ofBijective (LinearMap.extendScalarsOfIsLocalization S (Localization S)
    e.toLinearMap) e.bijective

end Vertex.Injective

include K in
theorem InjDimLE.of_local [IsNoetherianRing R]
    (h : ∀ (P : Ideal R) [P.IsMaximal],
      InjDimLE (Localization.AtPrime P) n (LocalizedModule P.primeCompl M)) :
    InjDimLE R n M := by
  induction n generalizing M with
  | zero =>
    rw [InjDimLE]
    exact injective_of_local fun P _ => h P
  | succ n ih =>
    obtain ⟨E,_,_,i,he,hi⟩ := embedding K (R := R) (M := M)
    have sh := Short.quotient hi
    refine sh.resolve he (ih ?_)
    intro P hp
    let S := P.primeCompl
    let f := LocalizedModule.mkLinearMap S M
    let g := LocalizedModule.mkLinearMap S E
    let l := LocalizedModule.mkLinearMap S (E ⧸ LinearMap.range i)
    have se := sh.localized (T := Localization S) S f g l
    exact se.shift (localized_injective S g he) (h P)

include K in
theorem injDim_iff_local [IsNoetherianRing R] :
    InjDimLE R n M ↔ ∀ (P : Ideal R) [P.IsMaximal],
      InjDimLE (Localization.AtPrime P) n (LocalizedModule P.primeCompl M) :=
  ⟨fun h P _ => h.localization P.primeCompl (LocalizedModule.mkLinearMap _ _),
    InjDimLE.of_local K⟩

include K in
theorem self_injDim_iff_local [IsNoetherianRing R] :
    InjDimLE R n R ↔ ∀ (P : Ideal R) [P.IsMaximal],
      InjDimLE (Localization.AtPrime P) n (Localization.AtPrime P) := by
  refine ⟨fun h P _ => h.localize_self P.primeCompl,fun h => InjDimLE.of_local K ?_⟩
  intro P hp
  exact Vertex.Injective.equiv (localized_ring P.primeCompl) (h P)

include K in
theorem gorenstein_iff_local [IsNoetherianRing R] :
    Gorenstein R ↔ ∃ n : ℕ, ∀ (P : Ideal R) [P.IsMaximal],
      InjDimLE (Localization.AtPrime P) n (Localization.AtPrime P) := by
  constructor
  · rintro ⟨_,n,hn⟩
    exact ⟨n,(self_injDim_iff_local K).mp hn⟩
  rintro ⟨n,hn⟩
  exact ⟨inferInstance,n,(self_injDim_iff_local K).mpr hn⟩

end CharTwo
