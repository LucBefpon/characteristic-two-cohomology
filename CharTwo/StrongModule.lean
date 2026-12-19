import CharTwo.StrongPositive
import CharTwo.IntegralPower
import CharTwo.VertexGorensteinEquiv

/-!
# Strong F-regularity in terms of finite Frobenius modules

The source of a splitting is a copy of the additive group of the ring
with action restricted along the e-th Frobenius endomorphism. We
require a positive exponent and finiteness of all these modules.
-/
namespace CharTwo
noncomputable section
open Vertex Vertex.FRegular
set_option autoImplicit false
set_option maxHeartbeats 650000


def Push (R : Type) (_e : ℕ) := R

namespace Push
variable {R : Type} [CommRing R] {e : ℕ}

instance : AddCommGroup (Push R e) := inferInstanceAs (AddCommGroup R)

def put (e : ℕ) : R ≃+ Push R e := AddEquiv.refl R

variable [CharP R 2]
instance : Module R (Push R e) := Module.compHom R (iterateFrobenius R 2 e)

theorem smul_put (e : ℕ) (a b : R) : a • put e b = put e (a^(2^e)*b) := rfl

def split {f : R →+ R} (hf : FLinear e f) : Push R e →ₗ[R] R where
  toFun := f
  map_add' := map_add f
  map_smul' a b := hf a b

theorem finite_iff : Module.Finite R (Push R e) ↔ (iterateFrobenius R 2 e).Finite := Iff.rfl

theorem finite_generators : Module.Finite R (Push R e) ↔
    ∃ (n : ℕ) (v : Fin n → R), ∀ x : R, ∃ a : Fin n → R, ∑ i, a i^(2^e) * v i = x := by
  constructor
  · intro h
    obtain ⟨n,u,hu⟩ := Module.Finite.exists_fin (R := R) (M := Push R e)
    refine ⟨n,fun i => (put e).symm (u i),fun x => ?_⟩
    obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun R (v := u) (x := put e x)).mp
      (by rw [hu];trivial)
    exact ⟨a,ha⟩
  · rintro ⟨n,v,hv⟩
    let u := fun i => put e (v i)
    refine ⟨Submodule.fg_def.mpr ⟨Set.range u,Set.finite_range u,top_unique ?_⟩⟩
    intro x _
    obtain ⟨a,ha⟩ := hv ((put e).symm x)
    exact (Submodule.mem_span_range_iff_exists_fun R).mpr ⟨a,ha⟩

end Push

/-- Splitting of every nonzero element in a finite Frobenius module. -/
structure StronglyFRegular (R : Type) [CommRing R] : Prop where
  domain : IsDomain R
  char : CharP R 2
  finite :
    letI := char
    ∀ e : ℕ, Module.Finite R (Push R e)
  splits :
    letI := char
    ∀ x : R, x ≠ 0 → ∃ e : ℕ, 0 < e ∧ ∃ f : Push R e →ₗ[R] R, f (Push.put e x) = 1

def Singularities (R : Type) [CommRing R] : Prop := Gorenstein R ∧ StronglyFRegular R

variable {R S : Type} [CommRing R] [CommRing S]

theorem StronglyFRegular.of_strong [IsDomain R] [CharP R 2] (h : Strong R)
    (hf : ∀ e, Module.Finite R (Push R e)) : StronglyFRegular R := by
  refine ⟨inferInstance,inferInstance,hf,fun x hx => ?_⟩
  obtain ⟨e,f,hp,hl,he⟩ := h.positive x hx
  exact ⟨e,hp,Push.split hl,he⟩

theorem StronglyFRegular.of_affine (K : Type) [Field K] [IsAlgClosed K] [CharP K 2]
    [Algebra K R] [Algebra.FiniteType K R] [IsDomain R] (h : Strong R) : StronglyFRegular R := by
  let := CharP.of_ringHom_of_ne_zero (algebraMap K R) 2 (by decide)
  exact .of_strong h fun e => Push.finite_iff.mpr (Normalization.finite_power K e)

theorem StronglyFRegular.strong (h : StronglyFRegular R) : Strong R := by
  let := h.char
  intro x hx
  obtain ⟨e,_,f,hf⟩ := h.splits x hx
  exact ⟨e,f.toAddMonoidHom.comp (Push.put e).toAddMonoidHom,fun a b =>
    f.map_smul a (Push.put e b),hf⟩

theorem Vertex.FRegular.Strong.of_equiv (e : S ≃+* R) (h : Strong R) : Strong S := by
  apply h.retract e.toRingHom e.symm.toAddEquiv.toAddMonoidHom
  · intro x y
    exact (map_mul e.symm (e x) y).trans (congrArg (· * _) (e.symm_apply_apply x))
  exact map_one e.symm

end
end CharTwo
