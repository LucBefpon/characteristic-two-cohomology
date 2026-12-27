import EvePairFibres

/-!
# Descending the coordinate of a section over a principal open

The section is defined on an arbitrary open of the receiver. Once its
pullback is defined throughout an affine test, use the global section
isomorphism on that test and the fppf scalar equalizer. A Cartesian
pullback of the principal localization transports the resulting equation
to every stalk upstairs over that principal open.
-/
namespace EvePair
open TopologicalSpace PrimeSpectrum Char2Atlas CharTwo.OrbitOpen QuotAtlas
open TargetBridge TargetBridge.LRS
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K R S T B Y : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    [CommRing T] [Algebra K T] [CommRing B] [Algebra K B]
    [TopologicalSpace Y] {P : LRS K Y} {U : Set R}
    {w : Test K U S} {f : Hom (Spec K S) P}

/-- The scalar of the section on an affine test whose image belongs to V. -/
theorem affine_value (F : Hom (Spec K T) P) (V : Opens Y) (s : P.obj V)
    (m : ∀ x, F.pt x ∈ V) :
    ∃ t : T, ∀ x (n : F.pt x ∈ V), Chart.atCoord K x t = F.map x (P.germ n s) := by
  let i : ⊤ ≤ preimage F.cont V := fun x _ => m x
  let v := (Spec K T).res i (F.pull V s)
  refine ⟨(Spec.global K T).symm v,fun x n => ?_⟩
  exact (congrArg ((Spec K T).germ (U := ⊤) (y := x) trivial)
    ((Spec.global K T).apply_symm_apply v)).trans
      (((Spec K T).germ_res i (y := x) trivial _).trans (F.pull_germ x n s))

theorem Overlaps.coordinate (h : Overlaps w f) {u : B →ₐ[K] T} {v : S →ₐ[K] T} {p : R →ₐ[K] B}
    (hu : Fppf u.toRingHom) (c : Cartesian w.val p u v)
    (V : Opens Y) (s : P.obj V) (m : ∀ x, (f.comp (Spec.map v)).pt x ∈ V) :
    ∃ d : B, ∀ x (n : (f.comp (Spec.map v)).pt x ∈ V),
      Chart.atCoord K x (u d) = (f.comp (Spec.map v)).map x (P.germ n s) := by
  let F := f.comp (Spec.map v)
  obtain ⟨t,ht⟩ := affine_value F V s m
  have agree {D : Type} [CommRing D] [Algebra K D] (l r : T →ₐ[K] D)
      (e : l.comp u = r.comp u) : l t = r t := by
    have eq : F.comp (Spec.map l) = F.comp (Spec.map r) := by
      have he : (l.comp v).comp w.val = (r.comp v).comp w.val := by
        rw [AlgHom.comp_assoc,AlgHom.comp_assoc,←c.square,
          ←AlgHom.comp_assoc,←AlgHom.comp_assoc,e]
      exact (congrArg (Hom.comp f) ((Spec.chart K S).map_comp v l)).trans
        ((h _ _ he).trans (congrArg (Hom.comp f) ((Spec.chart K S).map_comp v r)).symm)
    apply Spec.coord_ext K
    intro x
    have eq' := Hom.of_eq (U := V) eq x (m _) (m _) s
    exact (Spec.map_coord l x t).symm.trans ((congrArg ((Spec.map l).map x)
      (ht _ (m _))).trans (eq'.trans ((congrArg ((Spec.map r).map x)
        (ht _ (m _))).symm.trans (Spec.map_coord r x t))))
  obtain ⟨d,hd,_⟩ := IndB.scalar_descend hu t agree
  exact ⟨d,by rw [hd]; exact ht⟩

section
variable {r : R} {u : Localization.Away r →ₐ[K] T} {v : S →ₐ[K] T}
    (c : Cartesian w.val (IsScalarTower.toAlgHom K R (Localization.Away r)) u v)

include c in
theorem flat_local_side : FlatMap v := by
  let p := IsScalarTower.toAlgHom K R (Localization.Away r)
  have hp : FlatMap p := by
    change @Flat R (Localization.Away r) _ _ (algebraMap R (Localization.Away r)).toAlgebra
    rw [toAlgebra_algebraMap]
    exact flat_localization (Submonoid.powers r)
  apply flat_cartesian hp (p := w.val) (v := u)
  refine ⟨c.square.symm,?_⟩
  intro D _ _ l g e
  obtain ⟨t,⟨ht,ht'⟩,uniq⟩ := c.lift g l e.symm
  exact ⟨t,⟨ht',ht⟩,fun _ k => uniq _ ⟨k.2,k.1⟩⟩

include c in
theorem lift_local_prime (x : PrimeSpectrum S) (m : w.val r ∉ x.asIdeal) :
    ∃ z : PrimeSpectrum T, comap v.toRingHom z = x := by
  obtain ⟨E,_,_,a,ha⟩ := residue_test K x
  have units (d : Submonoid.powers r) : IsUnit ((a.comp w.val) d) := by
    obtain ⟨_,n,rfl⟩ := d
    rw [map_pow]
    exact (isUnit_iff_ne_zero.mpr fun e => m ((ha _).mp e)).pow n
  let g : Localization.Away r →ₐ[K] E := IsLocalization.liftAlgHom units
  obtain ⟨b,⟨_,hb⟩,_⟩ := c.lift g a (AlgHom.ext fun _ => IsLocalization.lift_eq _ _)
  refine ⟨comap b.toRingHom ⊥,PrimeSpectrum.ext (Ideal.ext fun t => ?_)⟩
  change b (v t) = 0 ↔ t ∈ x.asIdeal
  rw [show b (v t) = a t from DFunLike.congr_fun hb t,ha]

include c in
theorem Overlaps.fraction (h : Overlaps w f) (hu : Fppf u.toRingHom)
    (V : Opens Y) (s : P.obj V) (m : ∀ x : PrimeSpectrum S, w.val r ∉ x.asIdeal → f.pt x ∈ V) :
    ∃ (n : ℕ) (a : R), ∀ x : PrimeSpectrum S, w.val r ∉ x.asIdeal → ∀ hx : f.pt x ∈ V,
      (show Localization.AtPrime x.asIdeal from f.map x (P.germ hx s)) *
        Chart.atCoord K x (w.val (r ^ n)) = Chart.atCoord K x (w.val a) := by
  let p := IsScalarTower.toAlgHom K R (Localization.Away r)
  have eq (b : R) : u (p b) = v (w.val b) := DFunLike.congr_fun c.square b
  have un : IsUnit (v (w.val r)) := (eq r) ▸
    ((show IsUnit (p r) from IsLocalization.Away.algebraMap_isUnit r).map u)
  have land (z : PrimeSpectrum T) : (f.comp (Spec.map v)).pt z ∈ V :=
    m (comap v.toRingHom z) fun hz => z.isPrime.ne_top (z.asIdeal.eq_top_of_isUnit_mem hz un)
  obtain ⟨d,hd⟩ := h.coordinate hu c V s land
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj r d
  have hdn : u d * v (w.val (r ^ n)) = v (w.val a) := by
    rw [←eq,←eq,←map_mul,map_pow]
    exact congrArg u ha
  refine ⟨n,a,fun x hx hv => ?_⟩
  obtain ⟨z,rfl⟩ := lift_local_prime c x hx
  apply flat_stalk (flat_local_side c) z
  erw [map_mul,Spec.map_coord,Spec.map_coord]
  exact (congrArg (· * Chart.atCoord K z (v (w.val (r ^ n)))) (hd z hv).symm).trans
    ((map_mul (Chart.atCoord K z) _ _).symm.trans (congrArg (Chart.atCoord K z) hdn))

end

#print axioms affine_value
#print axioms Overlaps.coordinate
#print axioms flat_local_side
#print axioms lift_local_prime
#print axioms Overlaps.fraction

end
end EvePair
