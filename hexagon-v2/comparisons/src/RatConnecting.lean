import RatComplex

/-!
# Connecting maps on the complex of fixed vectors

Construction and the full long exact sequence for termwise short
exact sequences of vector-space cochain complexes. The sign convention
is to lift a cocycle and then take its differential.
-/

noncomputable section
namespace CharTwo.RatCoh.Cpx.SES
set_option autoImplicit false
variable {K : Type} [Field K] {C D E C' D' E' : Cpx K}
  (s : SES C D E) {n : ℕ}

theorem pi (n : ℕ) (x : C.V n) : s.p.f n (s.i.f n x) = 0 :=
  (s.ker _ _).mpr ⟨x, rfl⟩

theorem closed_left (x : C.V n) (hx : D.d n (s.i.f n x) = 0) : C.d n x = 0 := by
  apply s.mono (n+1)
  rw [← s.i.comm, hx, map_zero]

theorem lift_exists (z : E.Z n) :
    ∃ y : D.V n, s.p.f n y = z.val ∧ ∃ x : C.Z (n+1), s.i.f (n+1) x.val = D.d n y := by
  obtain ⟨y, hy⟩ := s.epi n z.val
  have he : s.p.f (n+1) (D.d n y) = 0 := by rw [← s.p.comm, hy, E.closed z]
  obtain ⟨x, hx⟩ := (s.ker _ _).mp he
  exact ⟨y, hy, ⟨x, LinearMap.mem_ker.mpr (s.closed_left x (by rw [hx, D.sq]))⟩, hx⟩

def lift (z : E.Z n) : D.V n := (s.lift_exists z).choose

def lifted (z : E.Z n) : C.Z (n+1) := (s.lift_exists z).choose_spec.2.choose

theorem lift_eq (z : E.Z n) : s.p.f n (s.lift z) = z.val :=
  (s.lift_exists z).choose_spec.1

theorem lifted_eq (z : E.Z n) : s.i.f (n+1) (s.lifted z).val = D.d n (s.lift z) :=
  (s.lift_exists z).choose_spec.2.choose_spec

theorem independent (z : E.Z n) {y : D.V n} {x : C.Z (n+1)}
    (hy : s.p.f n y = z.val) (hx : s.i.f (n+1) x.val = D.d n y) :
    C.cls _ (s.lifted z) = C.cls _ x := by
  obtain ⟨w, hw⟩ := (s.ker n (s.lift z - y)).mp (by
    rw [map_sub, lift_eq, hy, sub_self])
  apply (C.cls_eq_succ n _ _).mpr
  refine ⟨w, s.mono (n+1) ?_⟩
  rw [← s.i.comm, hw, map_sub, map_sub, s.lifted_eq, hx]

def liftClass (n : ℕ) : E.Z n →ₗ[K] C.H (n+1) where
  toFun z := C.cls _ (s.lifted z)
  map_add' z w := by
    rw [← map_add]
    exact s.independent _ (y := s.lift z + s.lift w)
      (by rw [map_add, lift_eq, lift_eq]; rfl)
      (by rw [Submodule.coe_add, map_add, lifted_eq, lifted_eq, map_add])
  map_smul' a z := by
    rw [RingHom.id_apply, ← map_smul]
    exact s.independent _ (y := a • s.lift z)
      (by rw [map_smul, lift_eq]; rfl)
      (by rw [Submodule.coe_smul_of_tower, map_smul, lifted_eq, map_smul])

theorem liftClass_boundary (n : ℕ) : E.B n ≤ LinearMap.ker (s.liftClass n) := by
  cases n with
  | zero => rw [B]; exact bot_le
  | succ n =>
    rintro _ ⟨z, rfl⟩
    obtain ⟨y, hy⟩ := s.epi n z
    apply LinearMap.mem_ker.mpr
    exact (s.independent (E.cob n z) (y := D.d n y) (x := 0)
      (by rw [← s.p.comm, hy]; rfl)
      (by rw [Submodule.coe_zero, map_zero, D.sq])).trans (map_zero _)

def delta (n : ℕ) : E.H n →ₗ[K] C.H (n+1) :=
  (E.B n).liftQ (s.liftClass n) (s.liftClass_boundary n)

theorem delta_cls (z : E.Z n) :
    s.delta n (E.cls n z) = C.cls (n+1) (s.lifted z) := rfl

theorem delta_eq (z : E.Z n) {y : D.V n} {x : C.Z (n+1)}
    (hy : s.p.f n y = z.val) (hx : s.i.f (n+1) x.val = D.d n y) :
    s.delta n (E.cls _ z) = C.cls _ x := s.independent z hy hx

theorem delta_natural (t : SES C' D' E') (a : C.Map C') (b : D.Map D') (c : E.Map E')
    (hi : ∀ n x, b.f n (s.i.f n x) = t.i.f n (a.f n x))
    (hp : ∀ n y, c.f n (s.p.f n y) = t.p.f n (b.f n y)) (n : ℕ) (z : E.H n) :
    a.onH (n+1) (s.delta n z) = t.delta n (c.onH n z) := by
  obtain ⟨w, rfl⟩ := E.onto n z
  rw [s.delta_cls, Map.onH_cls, Map.onH_cls]
  symm
  apply t.delta_eq _ (y := b.f n (s.lift w))
  · rw [← hp, s.lift_eq, Map.onZ_val]
  · rw [Map.onZ_val, ← hi, s.lifted_eq, b.comm]

theorem mono_zero : Function.Injective (s.i.onH 0) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨z, rfl⟩ := C.onto 0 x
  rw [Map.onH_cls, D.cls_zero₀] at hx
  rw [C.cls_zero₀]
  exact Subtype.ext (s.mono 0 ((congrArg Subtype.val hx).trans (map_zero _).symm))

theorem image_mid {y : D.Z n} (hy : s.p.f n y.val = 0) :
    ∃ x, s.i.onH n x = D.cls n y := by
  obtain ⟨x, hx⟩ := (s.ker _ _).mp hy
  have h : C.d n x = 0 := s.closed_left x (by rw [hx, D.closed y])
  exact ⟨C.cls n ⟨x, LinearMap.mem_ker.mpr h⟩, congrArg (D.cls n)
    (show s.i.onZ n _ = y from Subtype.ext hx)⟩

theorem exact_mid (n : ℕ) (y : D.H n) :
    s.p.onH n y = 0 ↔ ∃ x, s.i.onH n x = y := by
  constructor
  · intro h
    obtain ⟨z, rfl⟩ := D.onto n y
    rw [Map.onH_cls] at h
    cases n with
    | zero => exact s.image_mid (congrArg Subtype.val ((E.cls_zero₀ _).mp h))
    | succ n =>
      obtain ⟨v, hv⟩ := (E.cls_zero_succ n _).mp h
      obtain ⟨w, hw⟩ := s.epi n v
      have hz : s.p.f (n+1) (z - D.cob n w).val = 0 := by
        change s.p.f (n+1) (z.val - D.d n w) = 0
        rw [map_sub, ← s.p.comm, hw, hv, Map.onZ_val, sub_self]
      obtain ⟨x, hx⟩ := s.image_mid (y := z - D.cob n w) hz
      exact ⟨x, by rw [hx, map_sub, D.cls_cob, sub_zero]⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := C.onto n x
    rw [Map.onH_cls, Map.onH_cls]
    exact (congrArg (E.cls _) (show s.p.onZ n (s.i.onZ n z) = 0 from
      Subtype.ext (s.pi _ _))).trans (map_zero _)

theorem exact_right (n : ℕ) (z : E.H n) :
    s.delta n z = 0 ↔ ∃ y, s.p.onH n y = z := by
  constructor
  · intro hz
    obtain ⟨w, rfl⟩ := E.onto n z
    obtain ⟨x, hx⟩ := (C.cls_zero_succ n (s.lifted w)).mp hz
    have he : D.d n (s.lift w - s.i.f n x) = 0 := by
      rw [map_sub, s.i.comm, hx, s.lifted_eq, sub_self]
    let y : D.Z n := ⟨_, LinearMap.mem_ker.mpr he⟩
    refine ⟨D.cls _ y, (congrArg (E.cls n) (show s.p.onZ n y = w from ?_))⟩
    exact Subtype.ext ((map_sub (s.p.f n) _ _).trans
      (by rw [lift_eq, pi, sub_zero]))
  · rintro ⟨y, rfl⟩
    obtain ⟨w, rfl⟩ := D.onto n y
    exact (s.delta_eq (s.p.onZ n w) (y := w.val) (x := 0) rfl
      (by rw [Submodule.coe_zero, map_zero, D.closed w])).trans (map_zero _)

theorem exact_left (n : ℕ) (x : C.H (n+1)) :
    s.i.onH (n+1) x = 0 ↔ ∃ z, s.delta n z = x := by
  constructor
  · intro hx
    obtain ⟨w, rfl⟩ := C.onto _ x
    obtain ⟨y, hy⟩ := (D.cls_zero_succ n (s.i.onZ _ w)).mp hx
    have hz : E.d n (s.p.f n y) = 0 := by rw [s.p.comm, hy, Map.onZ_val, pi]
    let z : E.Z n := ⟨_, LinearMap.mem_ker.mpr hz⟩
    exact ⟨E.cls n z, s.delta_eq z (y := y) rfl hy.symm⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨w, rfl⟩ := E.onto n z
    rw [delta_cls, Map.onH_cls, D.cls_zero_succ]
    exact ⟨s.lift w, (s.lifted_eq w).symm⟩

end CharTwo.RatCoh.Cpx.SES
