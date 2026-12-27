import QuotAtlasFractions

/-!
Natural functions on an affine open union give sections by evaluating on
the actual local rings. Injectivity uses principal localizations and works
also for nonreduced test rings and for an empty union.
-/
namespace QuotAtlas.Sections
open TopologicalSpace PrimeSpectrum Char2Atlas CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false

variable {K R E S : Type} [Field K] [CommRing R] [Algebra K R] [Field E] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [CommRing S] [Algebra K S] {U : Set R}

def coord (K E : Type) [Field K] [Algebra K R] [Field E] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E] (p : PrimeSpectrum R) :
    R →ₐ[K] Base.rings K R E p :=
  (IsScalarTower.toAlgHom K R E).codRestrict _ (fun r => Base.regular K R E r p trivial)

theorem coord_unit {p : PrimeSpectrum R} {b : R} (hb : b ∉ p.asIdeal) :
    IsUnit (coord K E p b) := by
  have hn : algebraMap R E b ≠ 0 := fun h =>
    hb ((IsFractionRing.to_map_eq_zero_iff.mp h).symm ▸ p.asIdeal.zero_mem)
  have hr : (algebraMap R E b)⁻¹ ∈ Base.rings K R E p :=
    (Base.mem_iff K p _).mpr ⟨b,1,hb,(inv_mul_cancel₀ hn).trans (map_one _).symm⟩
  exact IsUnit.of_mul_eq_one (⟨_,hr⟩ : Base.rings K R E p) (Subtype.ext (mul_inv_cancel₀ hn))

def localTest (K E : Type) [Field K] [Algebra K R] [Field E] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E] (x : zariski U) :
    Test K U (Base.rings K R E x.val) :=
  ⟨coord K E x.val,by
    obtain ⟨b,hb,hn⟩ := (mem_zariski x.val).mp x.property
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨b,hb,rfl⟩) (coord_unit hn)⟩

def germValue (E : Type) [Field E] [Algebra K E] [Algebra R E]
    [IsScalarTower K R E] [IsFractionRing R E] (f : global (represented K U))
    (x : zariski U) : Base.rings K R E x.val :=
  atPoint (P := represented K U) f.val (localTest K E x)

theorem germ_generic (f : global (represented K U)) (x : zariski U)
    (h : Covers (IsScalarTower.toAlgHom K R E) U) :
    (germValue E f x : E) =
      atPoint (P := represented K U) f.val (⟨IsScalarTower.toAlgHom K R E,h⟩ : Test K U E) :=
  f.property (Base.rings K R E x.val).val (localTest K E x)

theorem same_germ (f : global (represented K U)) (x y : zariski U) :
    (germValue E f x : E) = (germValue E f y : E) := by
  have h : Covers (IsScalarTower.toAlgHom K R E) U :=
    (localTest K E x).property.comp (Base.rings K R E x.val).val
  exact (germ_generic f x h).trans (germ_generic f y h).symm

def read (E : Type) [Field E] [Algebra K E] [Algebra R E]
    [IsScalarTower K R E] [IsFractionRing R E] (U : Set R) :
    global (represented K U) →ₐ[K] Sections K E U where
  toFun f := ⟨fun x => germValue E f x,
    ⟨fun x => ⟨zariski U,x.property,le_rfl,fun y _ => same_germ f y x⟩,
      fun x => (germValue E f x).property⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem read_asFunction (s : Sections K E U) : read E U (asFunction s) = s := by
  apply sec_ext
  intro x
  obtain ⟨b,a,hb,ha⟩ := local_fraction s x
  have h := congrArg Subtype.val (value_spec s (localTest K E x) b a ha)
  have hn : algebraMap R E b ≠ 0 := fun h =>
    hb ((IsFractionRing.to_map_eq_zero_iff.mp h).symm ▸ x.val.asIdeal.zero_mem)
  exact mul_right_cancel₀ hn (h.trans (ha x).symm)

theorem read_restrict (a : R) :
    read E U (restrictGlobal K U a) =
      baseOn (Base.regular K R E) (show zariski U ≤ ⊤ from le_top) a := rfl

/-- A natural function on a union of principal opens is determined by
its value in the common field, if the union is nonempty. -/
theorem read_injective : Function.Injective (read (K := K) E U) := by
  intro f g e
  have eq (p : Test K U E) (hp : p.val = IsScalarTower.toAlgHom K R E) :
      atPoint (P := represented K U) f.val p = atPoint (P := represented K U) g.val p := by
    obtain ⟨M,hM⟩ := Ideal.exists_maximal E
    let x : zariski U := ⟨_, (covers_iff _ _).mp p.property ⟨M,hM.isPrime⟩⟩
    have h := congrArg (fun s : Sections K E U => s.val x) e
    rw [show p = push (Base.rings K R E x.val).val (localTest K E x) from Subtype.ext hp]
    exact (f.property (Base.rings K R E x.val).val (localTest K E x)).symm.trans
      (h.trans (g.property (Base.rings K R E x.val).val (localTest K E x)))
  have chart {b : R} (hb : b ∈ U) (hn : b ≠ 0) :
      let p := (principal K hb (Localization.Away b) (AlgHom.id K _)).val
      atPoint (P := represented K U) f.val p = atPoint (P := represented K U) g.val p := by
    intro p
    have hu : IsUnit (algebraMap R E b) :=
      isUnit_iff_ne_zero.mpr (mt IsFractionRing.to_map_eq_zero_iff.mp hn)
    let q : Test K U E := ⟨IsScalarTower.toAlgHom K R E,Ideal.eq_top_of_isUnit_mem _
      (Ideal.subset_span ⟨b,hb,rfl⟩) hu⟩
    let i := (principal K hb E).symm ⟨q,hu⟩
    have hi : push i p = q := congrArg Subtype.val ((principal K hb E).apply_symm_apply ⟨q,hu⟩)
    have hc (r : R) : i (algebraMap R (Localization.Away b) r) = algebraMap R E r :=
      DFunLike.congr_fun (congrArg Subtype.val hi) r
    have inj : Function.Injective i.toRingHom := by
      apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers b) _).mpr
      intro r t
      refine ⟨fun h => congrArg _ h,fun h => ?_⟩
      change i _ = i _ at h
      rw [hc,hc] at h
      exact congrArg _ (IsFractionRing.injective R E h)
    apply inj
    exact (f.property i p).trans ((eq _ (congrArg Subtype.val hi)).trans (g.property i p).symm)
  apply Subtype.ext
  funext L p
  apply sub_eq_zero.mp
  apply p.property.vanish
  intro b hb
  by_cases hn : b = 0
  · exact ⟨1,by rw [hn,map_zero,pow_one,zero_smul]⟩
  let D := Localization.Away (p.val b)
  let j := IsScalarTower.toAlgHom K L.ring D
  have hj : IsUnit ((push j p).val b) := IsLocalization.Away.algebraMap_isUnit (p.val b)
  let i := (principal K hb D).symm ⟨push j p,hj⟩
  let t := (principal K hb (Localization.Away b) (AlgHom.id K _)).val
  have ht : push i t = push j p :=
    congrArg Subtype.val ((principal K hb D).apply_symm_apply ⟨push j p,hj⟩)
  have h : algebraMap L.ring D (f.val L p) = algebraMap L.ring D (g.val L p) := by
    have hc := congrArg i (chart hb hn)
    refine (f.property j p).trans (?_ : _ = _)
    change atPoint (P := represented K U) f.val (push j p) = j (g.val L p)
    rw [← ht]
    exact (f.property i t).symm.trans (hc.trans ((g.property i t).trans
      ((congrArg (atPoint (P := represented K U) g.val) ht).trans (g.property j p).symm)))
  obtain ⟨⟨_,n,rfl⟩,he⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (p.val b)) D).mp h
  exact ⟨n,by rw [smul_eq_mul,mul_sub]; exact sub_eq_zero.mpr he⟩

def comparison (E : Type) [Field E] [Algebra K E] [Algebra R E]
    [IsScalarTower K R E] [IsFractionRing R E] (U : Set R) :
    global (represented K U) ≃ₐ[K] Sections K E U :=
  AlgEquiv.ofBijective (read E U) ⟨read_injective,fun s => ⟨asFunction s,read_asFunction s⟩⟩

#print axioms comparison

end
end QuotAtlas.Sections
