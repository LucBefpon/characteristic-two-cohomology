import PhaseTwo.NormalOrbitEvaluate

/-! # The rational endomorphism algebra of a nonsplit quotient is a field -/

noncomputable section
namespace PhaseTwo.NormalOrbit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {E C N L : Type} [Field E] [CommRing C] [Algebra E C]
    [AddCommGroup N] [Module E N] {G : AffineGroup E C}
    [Field L] [Algebra E L] [IsAlgClosed L] {F : (G.extendField L).Flag}
    {d : F.Data} {W : G.Representation N} {m : ℤ}
open HeightKernel Isotypic GaloisLayer NormalSplit

variable {K A M : Type} [Field K] [Algebra K E] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {H : AffineGroup K A} {V : H.Representation M}
    {P Q : Submodule K M} {j : G.Isomorphism (H.extendField E)}
    {s : Split d W m} {a : Decomposition V P Q}

namespace Grouped
variable (g : Grouped j s a) (u : a.I)

open HeightField
variable {T : H.Representation (a.space u)}
    (hT : T.TestMap a.pair.layer (a.space u).subtype)
    (i : g.Fibre u)

theorem evaluate_one (f : commutant T) (x : a.space u) :
    g.component u i ((1:E) ⊗ₜ[K] f.val x) =
      (g.evaluate u hT i f).val • g.component u i ((1:E) ⊗ₜ[K] x) :=
  g.acts_one u (g.evaluate_acts u hT i f) x

theorem evaluate_eq (f : commutant T) (c : g.field u i)
    (h : ∀ x, g.component u i ((1:E) ⊗ₜ[K] f.val x) =
      c.val • g.component u i ((1:E) ⊗ₜ[K] x)) : g.evaluate u hT i f = c := by
  obtain ⟨x,hx,hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (a.nonzero u)
  let y : a.space u := ⟨x,hx⟩
  have hy : y ≠ 0 := fun e => hz (congrArg Subtype.val e)
  exact Subtype.ext (smul_left_injective E (g.component_one u hy i)
    ((g.evaluate_one u hT i f y).symm.trans (h y)))

def evaluation : commutant T →ₐ[K] g.field u i where
  toFun := g.evaluate u hT i
  map_one' := by
    apply g.evaluate_eq
    intro x
    change _ = (1:E) • _
    rw [one_smul]
    rfl
  map_zero' := by
    apply g.evaluate_eq
    intro x
    change g.component u i ((1:E) ⊗ₜ[K] (0 : a.space u)) = (0:E) • _
    rw [TensorProduct.tmul_zero,map_zero,zero_smul]
  map_add' f k := by
    apply g.evaluate_eq
    intro x
    change g.component u i ((1:E) ⊗ₜ[K] (f.val x + k.val x)) =
      ((g.evaluate u hT i f).val + (g.evaluate u hT i k).val) • _
    rw [TensorProduct.tmul_add,map_add,g.evaluate_one u hT i f,g.evaluate_one u hT i k,add_smul]
  map_mul' f k := by
    apply g.evaluate_eq
    intro x
    change g.component u i ((1:E) ⊗ₜ[K] f.val (k.val x)) =
      ((g.evaluate u hT i f).val * (g.evaluate u hT i k).val) • _
    rw [g.evaluate_one u hT i f,g.evaluate_one u hT i k,mul_smul]
  commutes' c := by
    apply g.evaluate_eq
    intro x
    change g.component u i ((1:E) ⊗ₜ[K] (c • x)) = algebraMap K E c • _
    rw [TensorProduct.tmul_smul,TensorProduct.smul_tmul',Algebra.smul_def,mul_one,
      ← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]

def commutantEquiv [IsGalois K E] : commutant T ≃ₐ[K] g.field u i :=
  AlgEquiv.ofBijective (g.evaluation u hT i)
    ⟨g.evaluate_injective u hT i,g.evaluate_surjective u hT i⟩

theorem commutantEquiv_acts [IsGalois K E] (f : commutant T) :
    g.Acts u f.val i (g.commutantEquiv u hT i f).val :=
  g.evaluate_acts u hT i f

end Grouped
end PhaseTwo.NormalOrbit
