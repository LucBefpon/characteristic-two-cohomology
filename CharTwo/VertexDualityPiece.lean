import CharTwo.VertexDualityBridge

/-!
# The comparison in each internal degree

Project the equivalence on the graded direct sum to one summand. The
restriction is formed using genuine homogeneous representatives in the
ordinary Ext complex.
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
set_option autoImplicit false
variable {K A P R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing P] [Algebra K P]
    [CommRing R] [Algebra K R] [Algebra P R]
    {G : AffineGroup K A} {X : G.AlgebraAction P} {Y : G.AlgebraAction R}
    {U : IndexedAlgebra K P ℤ} {W : IndexedAlgebra K R ℤ}
    (h : Compatible X Y) (g : G.Point K) {n : ℕ} {j p : ℤ} {D s : ℕ}
    (hY : Graded W Y) (hd : G.separating)
open AffineGroup

def singleton (W : IndexedAlgebra K R ℤ) (D : ℕ) (j : ℤ) : Omega W D j →ₗ[K] sections W D :=
  (LinearMap.single K (Omega W D) j).codRestrict _ fun z => ⟨{j},fun _ hi =>
    Pi.single_eq_of_ne (fun e => hi (Finset.mem_singleton.mpr e)) z⟩

omit [Algebra P R] in
theorem singleton_self (z : Omega W D j) : (singleton W D j z).val j = z :=
  Pi.single_eq_same _ _

omit [Algebra P R] in
theorem singleton_injective : Function.Injective (singleton W D j) := fun x y h =>
  (singleton_self x).symm.trans ((congrArg (fun a : sections W D => a.val j) h).trans
    (singleton_self y))

omit [Algebra P R] in
theorem singleton_concentrated (z : Omega W D j) : concentrated j (singleton W D j z) :=
  fun _ e => Pi.single_eq_of_ne e z

omit [Algebra P R] in
theorem singleton_of_pure {y : sections W D} (hy : concentrated j y) :
    singleton W D j (y.val j) = y := by
  apply Subtype.ext
  funext i
  by_cases he : i = j
  · subst i; exact singleton_self _
  exact (singleton_concentrated _ _ he).trans (hy _ he).symm

variable (e : sections W D ≃ₗ[K] Ext K P R n)
    (he : ∀ j y, e y ∈ degree U W n (j-s) ↔ concentrated j y)

include he in
theorem restrict_equiv (j : ℤ) :
    ∃ f : Omega W D j ≃ₗ[K] degree U W n (j-s),
      ∀ x, (f x).val = e (singleton W D j x) := by
  let t := (e.toLinearMap.comp (singleton W D j)).codRestrict (degree U W n (j-s))
    (fun x => (he j _).mpr (singleton_concentrated x))
  have hb : Function.Bijective t := by
    constructor
    · intro x y h
      exact singleton_injective (e.injective (congrArg Subtype.val h))
    intro y
    obtain ⟨z,hz⟩ := e.surjective y.val
    have h : concentrated j z := (he j z).mp (hz.symm ▸ y.property)
    exact ⟨z.val j,Subtype.ext ((congrArg e (singleton_of_pure h)).trans hz)⟩
  exact ⟨LinearEquiv.ofBijective t hb,fun _ => rfl⟩

variable (Q : G.Representation (sections W D))
    (hq : ∀ g z j, (Q.onPoints g z).val j = hY.omegaAction D j g (z.val j))

omit [Algebra P R] in
include hq in
theorem singleton_action (z : Omega W D j) :
    Q.onPoints g (singleton W D j z) = singleton W D j (hY.omegaAction D j g z) := by
  apply Subtype.ext
  funext i
  rw [hq]
  by_cases he : i = j
  · subst i; rw [singleton_self,singleton_self]
  rw [singleton_concentrated z i he,singleton_concentrated _ i he,map_zero]

end
end CharTwo.Canonical.Ambient
