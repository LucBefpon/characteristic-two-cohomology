import RatFirst

/-!
# Restriction of fixed-vector cohomology

Only the target resolution needs to remain injective over the smaller
group. A comparison may be given one term at a time. We construct one,
and the induced map agrees with the release for every choice.
-/

noncomputable section
namespace CharTwo.RatCoh
open AffineGroup Bar.Alternate Bar.FiniteGroup Bar.Resolution
open TermsFixed
set_option autoImplicit false
attribute [local instance] Rep.action Rep.tower

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {G : AffineGroup K A} {H : AffineGroup K B}

section
variable [Module.Finite K A] [Module.Finite K B]
  (f : G.Hom H) (I : RationalTerms H) (J : RationalTerms G)

def projection (n : ℕ) : J.model.space →ₗ[G.Dual] (J.obj n).space := J.terms.coord n

theorem projection_incl (n : ℕ) (x : (J.obj n).space) :
    projection J n (J.inclusion n x) = x := J.terms.coord_incl n x

theorem incl_projection (n : ℕ) {x : J.model.space} (hx : x ∈ J.model.term n) :
    J.inclusion n (projection J n x) = x := by
  obtain ⟨y, hy⟩ := hx
  exact (congrArg ((J.inclusion n) ∘ (projection J n)) hy.symm).trans
    ((congrArg (J.inclusion n) (projection_incl J n y)).trans hy)

theorem incl_act (n : ℕ) (a : G.Dual) (x : (J.obj n).space) :
    J.inclusion n (a • x) = a • J.inclusion n x :=
  (show (J.obj n).space →ₗ[G.Dual] J.model.space from J.terms.incl n).map_smul _ _

structure Over where
  map : ∀ n, (I.obj n).space →ₗ[K] (J.obj n).space
  equivariant : ∀ n, (pullRep f (I.obj n).rep).Intertwines (J.obj n).rep (map n)
  start : ∀ c : K, map 0 (I.start c) = J.start c
  comm : ∀ n x, J.d n (map n x) = map (n+1) (I.d n x)

namespace Over
variable {f I J} (u : Over f I J)

theorem linear (n : ℕ) (a : G.Dual) (x : (I.obj n).space) :
    u.map n (f.dual a • x) = a • u.map n x := by
  have e := (Comodule.intertwines_iff _ _ _).mp (u.equivariant n) a x
  rw [pullRep_action] at e
  exact e.symm

def onFixed (n : ℕ) : fixed (I.obj n) →ₗ[K] fixed (J.obj n) :=
  ((u.map n).comp (fixed (I.obj n)).subtype).codRestrict _ fun x => by
    apply (fixed_iff _ _).mpr
    intro a
    change a • u.map n x.val = Dual.augmentation G a • u.map n x.val
    rw [← u.linear, (fixed_iff _ _).mp x.property, f.dual_aug, map_smul]

def invMap : Cpx.Map (inv I) (inv J) where
  f := u.onFixed
  comm n x := Subtype.ext (u.comm n x.val)

def pack : I.model.space →ₗ[K] J.model.space :=
  Restriction.assemble I.model fun n =>
    (J.inclusion n).comp ((u.map n).comp
      (((projection I n).comp (I.model.term n).subtype).restrictScalars K))

theorem pack_incl (n : ℕ) (x : (I.obj n).space) :
    u.pack (I.inclusion n x) = J.inclusion n (u.map n x) := by
  unfold pack
  have hx : I.inclusion n x ∈ I.model.term n := I.terms.incl_mem n x
  rw [Restriction.assemble_apply I.model _ n hx]
  exact congrArg (fun y => J.inclusion n (u.map n y)) (projection_incl I n x)

def total : Restriction.Comparison f.dual I.model J.model where
  map := u.pack
  linear := by
    apply Restriction.assemble_linear
    intro n a x
    change J.inclusion n (u.map n (projection I n (f.dual a • x.val))) =
      a • J.inclusion n (u.map n (projection I n x.val))
    rw [map_smul, u.linear, incl_act]
  chain := by
    apply Restriction.total_ext I.model
      (f := (J.model.d.restrictScalars K).comp u.pack)
      (g := u.pack.comp (I.model.d.restrictScalars K))
    intro n t ht
    obtain ⟨y, rfl⟩ : ∃ y, I.inclusion n y = t := ht
    change J.model.d (u.pack (I.inclusion n y)) = u.pack (I.model.d (I.inclusion n y))
    rw [u.pack_incl, J.inclusion_d, I.inclusion_d, u.pack_incl, u.comm]
  degree := by
    intro n t ht
    obtain ⟨x, rfl⟩ : ∃ x, I.inclusion n x = t := ht
    change u.pack (I.inclusion n x) ∈ _
    rw [u.pack_incl]
    exact J.terms.incl_mem _ _
  start c := (u.pack_incl 0 (I.start c)).trans (congrArg (J.inclusion 0) (u.start c))

theorem onCycle {n : ℕ} (x : (inv I).Z n) :
    u.total.onCycle f.dual_aug (toCycles I n x) = toCycles J n (u.invMap.onZ n x) := by
  apply cycle_ext J
  change u.pack ((toCycles I n x).val (generator (Dual.augmentation H))) = _
  rw [toCycles_one, toCycles_one, u.pack_incl]
  rfl

variable (f I J)

def unpack (a : Restriction.Comparison f.dual I.model J.model) : Over f I J where
  map n := ((projection J n).restrictScalars K).comp (a.map.comp (I.inclusion n))
  equivariant n := by
    apply (Comodule.intertwines_iff _ _ _).mpr
    intro b x
    rw [pullRep_action]
    change b • projection J n (a.map (I.inclusion n x)) =
      projection J n (a.map (I.inclusion n (f.dual b • x)))
    rw [incl_act, a.linear b _, map_smul]
  start c := (congrArg (projection J 0) (a.start c)).trans (projection_incl J 0 (J.start c))
  comm n x := by
    apply J.inclusion_injective (n+1)
    change J.inclusion (n+1) (J.d n (projection J n (a.map (I.inclusion n x)))) =
      J.inclusion (n+1) (projection J (n+1) (a.map (I.inclusion (n+1) (I.d n x))))
    have e (m : ℕ) (y : (I.obj m).space) :
        J.inclusion m (projection J m (a.map (I.inclusion m y))) = a.map (I.inclusion m y) :=
      incl_projection J m (a.degree m _ (I.terms.incl_mem m y))
    rw [← J.inclusion_d, e, a.chain _, I.inclusion_d, e]

attribute [local instance] dualFinite

def compare [CharP K 2] : Over f I J :=
  unpack f I J (Restriction.compare f.dual I.model J.model f.dual_aug)

end Over
end

namespace First
variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
  (φ : G.Hom H)
attribute [local instance] finite_first finite_dist
variable (I : RationalTerms H.firstGroup) (J : RationalTerms G.firstGroup)

/-- The map is literally termwise restriction of a fixed vector followed
by the given comparison of augmented rational complexes. -/
theorem toFirst_restrict (u : Over φ.first I J) (n : ℕ) (x : (inv I).H n) :
    φ.pullExt (toFirst H I n x).val =
      (toFirst G J n (u.invMap.onH n x)).val := by
  revert x
  refine ((inv I).onto n).forall.mpr ?_
  intro z
  let P := Restriction.transport φ.first.dual I.model J.model φ.first.dual_aug
  apply (G.alternateExt J.model).injective
  have a := Restriction.transport_derived φ.first.dual I.model J.model φ.first.dual_aug
    (toFirst H I n ((inv I).cls n z)).val
  have b : P (H.alternateExt I.model (toFirst H I n ((inv I).cls n z)).val) =
      P (I.model.fromHom n (I.model.classOf n (toCycles I n z))) :=
    congrArg P (toFirst_val H I ((inv I).cls n z))
  have c := Restriction.natural φ.first.dual I.model J.model φ.first.dual_aug u.total
    (toCycles I n z)
  have d := congrArg (fun w => J.model.fromHom n (J.model.classOf n w)) (u.onCycle z)
  exact a.symm.trans (b.trans (c.trans (d.trans
    (toFirst_val G J ((inv J).cls n (u.invMap.onZ n z))).symm)))

theorem restrict_independent (u v : Over φ.first I J) (n : ℕ) :
    u.invMap.onH n = v.invMap.onH n := by
  apply LinearMap.ext
  intro x
  apply (toFirst G J n).injective
  exact Subtype.ext ((toFirst_restrict φ I J u n x).symm.trans (toFirst_restrict φ I J v n x))

end First
end CharTwo.RatCoh

#print axioms CharTwo.RatCoh.Over.compare
#print axioms CharTwo.RatCoh.First.toFirst_restrict
#print axioms CharTwo.RatCoh.First.restrict_independent
