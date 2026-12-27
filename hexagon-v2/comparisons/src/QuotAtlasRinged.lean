import QuotAtlasStalkMap

/-! Morphisms with specified regular affine coordinates into the open.
No dominant-map assumption. Values on all restrictions are forced. -/
namespace QuotAtlas
open TopologicalSpace PrimeSpectrum Char2Atlas
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 670000

variable {K R E Q Z : Type} [Field K] [CommRing R] [Algebra K R] [Field E] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [Field Q] [Algebra K Q] [TopologicalSpace Z] {M : Z → Subalgebra K Q} {U : Set R}
    {F H : RingedMap (openRings K E U) M} {v : R →ₐ[K] Q}

def Gives (F : RingedMap (openRings K E U) M) (v : R →ₐ[K] Q) : Prop :=
  ∀ x r, (F.app ⊤ (openCoord K E U r)).val ⟨x,trivial⟩ = v r

theorem Gives.unit (h : Gives F v) (x : Z) (r : R) {a : M x} (ha : a.val = v r) :
    IsUnit a ↔ r ∉ (F.pt x).val.asIdeal := by
  obtain ⟨u,hl,hu⟩ := F.stalk (open_reps K E U) x
  have e : u (Sections.coord K E (F.pt x).val r) = a :=
    (hu ⊤ trivial (openCoord K E U r)).trans (Subtype.ext ((h x r).trans ha.symm))
  rw [←e,isUnit_map_iff,coord_unit_iff]

theorem Gives.equation (h : Gives F v) {V : Opens (zariski U)} (s : Sec (openRings K E U) V)
    (x : Z) (hx : F.pt x ∈ V) {b a : R}
    (hs : s.val ⟨F.pt x,hx⟩ * algebraMap R E b = algebraMap R E a) :
    (F.app V s).val ⟨x,hx⟩ * v b = v a := by
  obtain ⟨u,_,hu⟩ := F.stalk (open_reps K E U) x
  have he (r : R) : (u (Sections.coord K E (F.pt x).val r) : Q) = v r :=
    (congrArg Subtype.val (hu ⊤ trivial (openCoord K E U r))).trans (h x r)
  have eq : germ (openRings K E U) ⟨F.pt x,hx⟩ s * Sections.coord K E (F.pt x).val b =
      Sections.coord K E (F.pt x).val a := Subtype.ext hs
  have e := congrArg u eq
  rw [map_mul,hu] at e
  rw [←he,←he]
  exact congrArg Subtype.val e

theorem Gives.unique (h : Gives F v) (k : Gives H v) : F = H := by
  have hpt (x : Z) : F.pt x = H.pt x := by
    apply Subtype.ext
    apply PrimeSpectrum.ext
    ext r
    let a := germ M (U := preimage F.cont ⊤) ⟨x,trivial⟩ (F.app ⊤ (openCoord K E U r))
    exact not_iff_not.mp ((h.unit x r (a := a) (h x r)).symm.trans
      (k.unit x r (a := a) (h x r)))
  apply RingedMap.ext (funext hpt)
  intro V s x hx hy
  obtain ⟨b,a,hb,he⟩ := (Base.mem_iff K (F.pt x).val _).mp (sec_mem s ⟨F.pt x,hx⟩)
  have eq : (⟨F.pt x,hx⟩ : V) = ⟨H.pt x,hy⟩ := Subtype.ext (hpt x)
  let t := germ M (U := preimage F.cont ⊤) ⟨x,trivial⟩ (F.app ⊤ (openCoord K E U b))
  have hn : v b ≠ 0 := by
    rw [←h x b]
    exact ((h.unit x b (a := t) (h x b)).mpr hb).map (M x).val |>.ne_zero
  exact mul_right_cancel₀ hn ((h.equation s x hx he).trans
    (k.equation s x hy (by rw [←eq]; exact he)).symm)

theorem ringed_of_coordinates (f : Z → zariski U) (hf : Continuous f) (v : R →ₐ[K] Q)
    (c : ∀ x, R →ₐ[K] M x) (hc : ∀ x r, (c x r : Q) = v r)
    (hu : ∀ x r, IsUnit (c x r) ↔ r ∉ (f x).val.asIdeal) :
    ∃! F : RingedMap (openRings K E U) M, F.pt = f ∧ Gives F v := by
  choose u hs using fun x => (coord_lift (E := E) (f x).val (c x) (hu x)).exists
  let pull (V : Opens (zariski U)) (s : Sec (openRings K E U) V) (x : preimage hf V) : Q :=
    u x.val (germ (openRings K E U) ⟨f x.val,x.property⟩ s)
  have loc (V : Opens (zariski U)) (s : Sec (openRings K E U) V) : Locally (pull V s) := by
    intro x
    let y : V := ⟨f x.val,x.property⟩
    obtain ⟨W,hw,hi,he⟩ := sec_locally s y
    obtain ⟨b,a,hb,ha⟩ := (Base.mem_iff K (f x.val).val _).mp (sec_mem s y)
    have hn : v b ≠ 0 := (hc x.val b) ▸ (((hu x.val b).mpr hb).map (M x.val).val).ne_zero
    have eq (z : preimage hf V) (hz : z.val ∈ preimage hf W) : pull V s z * v b = v a := by
      have h : germ (openRings K E U) ⟨f z.val,z.property⟩ s * Sections.coord K E (f z.val).val b =
          Sections.coord K E (f z.val).val a := Subtype.ext (by
        change s.val ⟨f z.val,z.property⟩ * algebraMap R E b = algebraMap R E a
        rw [he ⟨f z.val,z.property⟩ hz]
        exact ha)
      have hu' := congrArg (u z.val) h
      rw [map_mul,(hs _).2,(hs _).2] at hu'
      rw [←hc z.val b,←hc z.val a]
      exact congrArg Subtype.val hu'
    exact ⟨preimage hf W,hw,preimage_le hf hi,fun z hz =>
      mul_right_cancel₀ hn ((eq z hz).trans (eq x hw).symm)⟩
  let app (V : Opens (zariski U)) : Sec (openRings K E U) V →ₐ[K] Sec M (preimage hf V) := {
    toFun s := ⟨pull V s,loc V s,fun x => (u x.val (germ (openRings K E U) ⟨f x.val,x.property⟩ s)).property⟩
    map_zero' := sec_ext fun x => congrArg Subtype.val (map_zero (u x.val))
    map_one' := sec_ext fun x => congrArg Subtype.val (map_one (u x.val))
    map_add' s t := sec_ext fun x => congrArg Subtype.val (map_add (u x.val)
      (germ (openRings K E U) ⟨f x.val,x.property⟩ s) (germ (openRings K E U) ⟨f x.val,x.property⟩ t))
    map_mul' s t := sec_ext fun x => congrArg Subtype.val (map_mul (u x.val)
      (germ (openRings K E U) ⟨f x.val,x.property⟩ s) (germ (openRings K E U) ⟨f x.val,x.property⟩ t))
    commutes' k := sec_ext fun x => congrArg Subtype.val ((u x.val).commutes k) }
  let F : RingedMap (openRings K E U) M :=
    ⟨f,hf,app,fun _ _ => rfl,fun _ x _ _ h => (hs x).1.map_nonunit _ h⟩
  have h : Gives F v := fun x r => (congrArg Subtype.val ((hs x).2 r)).trans (hc x r)
  exact ⟨F,⟨rfl,h⟩,fun _ h' => h'.2.unique h⟩

#print axioms Gives.equation
#print axioms Gives.unique
#print axioms ringed_of_coordinates

end
end QuotAtlas
