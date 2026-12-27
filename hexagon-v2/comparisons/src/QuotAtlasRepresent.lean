import QuotAtlasRinged

/-! Affine integral tests and locally ringed maps into the open are
equivalent. This includes maps with a kernel, for example residue points.
The coordinate formula also identifies the pull on every subopen. -/
namespace QuotAtlas
open TopologicalSpace PrimeSpectrum Char2Atlas CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R E S Q : Type} [Field K] [CommRing R] [Algebra K R] [Field E] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E] {U : Set R}
    [CommRing S] [Algebra K S] [Field Q] [Algebra K Q] [Algebra S Q]
    [IsScalarTower K S Q] [IsFractionRing S Q]

theorem affine_lift {j : R →ₐ[K] S} (h : Covers j U) :
    ∃! F : RingedMap (openRings K E U) (Base.rings K S Q),
      Gives F ((IsScalarTower.toAlgHom K S Q).comp j) := by
  let f (p : PrimeSpectrum S) : zariski U := ⟨comap j.toRingHom p,(covers_iff _ _).mp h p⟩
  have hf : Continuous f := (continuous_comap _).subtype_mk _
  let c := fun p => (Sections.coord K Q p).comp j
  have hu (p : PrimeSpectrum S) (r : R) : IsUnit (c p r) ↔ r ∉ (f p).val.asIdeal :=
    coord_unit_iff p (j r)
  obtain ⟨F,⟨_,hg⟩,_⟩ := ringed_of_coordinates (E := E) (M := Base.rings K S Q) f hf
    ((IsScalarTower.toAlgHom K S Q).comp j) c (fun _ _ => rfl) hu
  exact ⟨F,hg,fun _ hg' => hg'.unique hg⟩

theorem affine_point {j : R →ₐ[K] S} {F : RingedMap (openRings K E U) (Base.rings K S Q)}
    (h : Gives F ((IsScalarTower.toAlgHom K S Q).comp j)) (p : PrimeSpectrum S) :
    (F.pt p).val = comap j.toRingHom p := by
  apply PrimeSpectrum.ext
  ext r
  exact not_iff_not.mp ((h.unit p r (a := Sections.coord K Q p (j r)) rfl).symm.trans
    (coord_unit_iff p (j r)))

variable [IsDomain S]

def affineSections (K S Q : Type) [Field K] [CommRing S] [Algebra K S] [Field Q] [Algebra K Q]
    [Algebra S Q] [IsScalarTower K S Q] [IsFractionRing S Q] [IsDomain S] :
    S ≃ₐ[K] Sec (Base.rings K S Q) ⊤ := by
  let f := baseOn (Base.regular K S Q) (show (⊤ : Opens (PrimeSpectrum S)) ≤ ⊤ from le_rfl)
  let := f.toRingHom.toAlgebra
  let : IsLocalization.Away (1 : S) (Sec (Base.rings K S Q) ⊤) :=
    Base.away K Q 1 ⊤ (fun p => by rw [basicOpen_one])
  apply AlgEquiv.ofBijective f
  refine ⟨IsLocalization.injective (Sec (Base.rings K S Q) ⊤)
    (powers_le_nonZeroDivisors_of_noZeroDivisors one_ne_zero),fun s => ?_⟩
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj (1 : S) s
  rw [map_one,one_pow,mul_one] at ha
  exact ⟨a,ha.symm⟩

def readMap (F : RingedMap (openRings K E U) (Base.rings K S Q)) : R →ₐ[K] S :=
  (affineSections K S Q).symm.toAlgHom.comp ((F.app ⊤).comp (openCoord K E U))

theorem gives_read (F : RingedMap (openRings K E U) (Base.rings K S Q)) :
    Gives F ((IsScalarTower.toAlgHom K S Q).comp (readMap F)) := by
  intro p r
  exact congrArg (fun s : Sec (Base.rings K S Q) ⊤ => s.val ⟨p,trivial⟩)
    ((affineSections K S Q).apply_symm_apply (F.app ⊤ (openCoord K E U r))).symm

theorem read_unique {j : R →ₐ[K] S} {F : RingedMap (openRings K E U) (Base.rings K S Q)}
    (h : Gives F ((IsScalarTower.toAlgHom K S Q).comp j)) : readMap F = j :=
  AlgHom.ext fun r => IsFractionRing.injective S Q
    (((gives_read F) ⊥ r).symm.trans (h ⊥ r))

def asTest (F : RingedMap (openRings K E U) (Base.rings K S Q)) : Test K U S :=
  ⟨readMap F,(covers_iff _ _).mpr fun p =>
    (affine_point (gives_read F) p) ▸ (F.pt p).property⟩

theorem asTest_bijective :
    Function.Bijective (asTest (K := K) (E := E) (Q := Q) (S := S) (U := U)) := by
  constructor
  · intro F H he
    have e : readMap F = readMap H := congrArg Subtype.val he
    have h := gives_read F
    rw [e] at h
    exact h.unique (gives_read H)
  intro p
  obtain ⟨F,hF,_⟩ := affine_lift (E := E) (Q := Q) p.property
  exact ⟨F,Subtype.ext (read_unique hF)⟩

def representedOpen (E Q : Type) [Field E] [Algebra K E] [Algebra R E]
    [IsScalarTower K R E] [IsFractionRing R E] [Field Q] [Algebra K Q] [Algebra S Q]
    [IsScalarTower K S Q] [IsFractionRing S Q] (U : Set R) :
    Test K U S ≃ RingedMap (openRings K E U) (Base.rings K S Q) :=
  (Equiv.ofBijective asTest asTest_bijective).symm

theorem represented_coords (p : Test K U S) :
    Gives (representedOpen E Q U p) ((IsScalarTower.toAlgHom K S Q).comp p.val) := by
  have h : readMap (representedOpen E Q U p) = p.val :=
    congrArg Subtype.val ((representedOpen E Q U).symm_apply_apply p)
  have he := gives_read (representedOpen E Q U p)
  rwa [h] at he

theorem represented_point (p : Test K U S) (q : PrimeSpectrum S) :
    ((representedOpen E Q U p).pt q).val = comap p.val.toRingHom q :=
  affine_point (represented_coords p) q

#print axioms affine_lift
#print axioms asTest_bijective
#print axioms representedOpen
#print axioms represented_coords
#print axioms represented_point

end
end QuotAtlas
