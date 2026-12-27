import CharTwo.BarAlternateRational
import CharTwo.BarAlternateFunctor
import CharTwo.BarComoduleRestriction

/-!
# Restriction of self-Ext for a morphism of finite group schemes

All maps and homotopies in the criterion are rational intertwiners
after pulling back the source coaction. In particular a comparison
may be specified solely in terms of the two representations.
-/

namespace CharTwo.Bar.Alternate.Pullback
noncomputable section
open AffineGroup FiniteGroup Resolution Restriction
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {G : AffineGroup K A} {J : AffineGroup K B} (f : G.Hom J)
  [Module.Finite K A] [Module.Finite K B]
  (R : Model (Dual.augmentation J)) (S : Model (Dual.augmentation G))

theorem intertwines (t : R.space →ₗ[K] S.space) :
    (pullRep f R.totalRep).Intertwines S.totalRep t ↔ Restriction.Linear f.dual t := by
  rw [Comodule.intertwines_iff]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro x
  rw [pullRep_action,Model.totalRep,Model.totalRep,ofModule_action,ofModule_action]
  exact eq_comm

structure IsComparison (t : R.space →ₗ[K] S.space) : Prop where
  equivariant : (pullRep f R.totalRep).Intertwines S.totalRep t
  chain : ∀ x, S.d (t x) = t (R.d x)
  degree : ∀ n, ∀ x ∈ R.term n, t x ∈ S.term n
  start : ∀ c : K, t (R.start (c : Ground (Dual.augmentation J))) =
    S.start (c : Ground (Dual.augmentation G))

def IsComparison.toComparison {t : R.space →ₗ[K] S.space} (ht : IsComparison f R S t) :
    Restriction.Comparison f.dual R S :=
  ⟨t,(intertwines f R S t).mp ht.equivariant,ht.chain,ht.degree,ht.start⟩

theorem ofComparison (u : Restriction.Comparison f.dual R S) :
    IsComparison f R S u.map :=
  ⟨(intertwines f R S _).mpr u.linear,u.chain,u.degree,u.start⟩

def Homotopy (q : ℕ) (a b : R.space →ₗ[K] S.space) : Prop :=
  ∃ h : R.space →ₗ[K] S.space,
    (pullRep f R.totalRep).Intertwines S.totalRep h ∧
    (∀ x ∈ R.term 0, q = 0 → h x = 0) ∧ (∀ x ∈ R.term 0, h x ∈ S.term (q-1)) ∧
    (∀ n, ∀ x ∈ R.term (n+1), h x ∈ S.term (n+q)) ∧
    ∀ x, S.d (h x) + h (R.d x) = a x - b x

theorem homotopy_iff (q : ℕ) (a b : R.space →ₗ[K] S.space) :
    Homotopy f R S q a b ↔ GradedHomotopic f.dual R S q a b := by
  constructor
  · rintro ⟨h,hh,h0,h1,h2,he⟩
    exact ⟨h,(intertwines f R S h).mp hh,⟨h0,h1,h2⟩,he⟩
  · rintro ⟨h,hh,⟨h0,h1,h2⟩,he⟩
    exact ⟨h,(intertwines f R S h).mpr hh,h0,h1,h2,he⟩

theorem unique {t v : R.space →ₗ[K] S.space} (ht : IsComparison f R S t)
    (hv : IsComparison f R S v) : Homotopy f R S 0 t v :=
  (homotopy_iff f R S _ _ _).mpr
    ((ht.toComparison f R S).uniqueness (hv.toComparison f R S) f.dual_aug)

variable [CharP K 2]
attribute [local instance] dualFinite

def comparison : R.space →ₗ[K] S.space :=
  (Restriction.compare f.dual R S f.dual_aug).map

theorem comparison_spec : IsComparison f R S (comparison f R S) :=
  ofComparison f R S _

def derivedMap : R.Ext →ₐ[K] S.Ext := transport f.dual R S f.dual_aug

theorem derivedMap_iff {t : R.space →ₗ[K] S.space} (ht : IsComparison f R S t) {q : ℕ}
    {T : R.cycles} {D : S.cycles} (hT : R.Raises R T.val q) (hD : S.Raises S D.val q) :
    derivedMap f R S (R.cls T) = S.cls D ↔
      Homotopy f R S q (t.comp (T.val.restrictScalars K)) ((D.val.restrictScalars K).comp t) :=
  (Restriction.square_iff f.dual R S f.dual_aug (ht.toComparison f R S) hT hD).trans
    (homotopy_iff f R S _ _ _).symm

theorem derivedMap_grade {q : ℕ} {x : R.Ext} (hx : x ∈ R.grade q) :
    derivedMap f R S x ∈ S.grade q := transport_degree f.dual R S f.dual_aug hx

end
end CharTwo.Bar.Alternate.Pullback
