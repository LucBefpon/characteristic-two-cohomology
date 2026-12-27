import Char2AtlasSheafOperator

/-! Starting with a quasi-affine presentation over an arbitrary algebra B,
derive the canonical open chart over the algebra R of global functions.
B need not be a domain and the map B → R need not be injective. -/
namespace Char2Atlas.GivenSheaf
open TopologicalSpace PrimeSpectrum
noncomputable section
set_option autoImplicit false

variable {K E Y ι B R : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {O : Opens Y} {P : GivenSheaf K E Y} {T : ι → Subalgebra K E}
    [CommRing B] [Algebra K B] [Algebra B E] [CommRing R] [Algebra K R]

namespace Patch
variable (c : P.Patch B O)

theorem avoids (x : O) (b : B) :
    b ∉ (c.pt x).asIdeal ↔
    ∃ (W : Opens Y) (_ : x.val ∈ W) (i : W ≤ O), IsUnit (P.res i (c.coord b)) := by
  constructor
  · intro hb
    obtain ⟨f, hf, _, him⟩ := basis c.emb x x.property
    let d := f * b
    have hd : (basicOpen d : Set (PrimeSpectrum B)) ⊆ Set.range c.pt :=
      fun _ h => him (basicOpen_mul_le_left f b h)
    let := (c.atBasic d).toRingHom.toAlgebra
    let : IsLocalization.Away d (P.obj (overBasic c.emb d)) := c.principal d hd
    exact ⟨overBasic c.emb d, ⟨x, (c.pt x).isPrime.mul_notMem hf hb, rfl⟩, overBasic_le c.emb d,
      IsLocalization.Away.isUnit_of_dvd (S := P.obj (overBasic c.emb d)) d (dvd_mul_left b f)⟩
  · rintro ⟨W, hw, i, hu⟩ hb
    obtain ⟨f, hf, j, him⟩ := basis c.emb x hw
    let := (c.atBasic f).toRingHom.toAlgebra
    let : IsLocalization.Away f (P.obj (overBasic c.emb f)) := c.principal f him
    have h : IsUnit (c.atBasic f b) := by
      have hh := hu.map (P.res j)
      rw [P.comp] at hh
      exact hh
    obtain ⟨n, t, ht⟩ :=
      (IsLocalization.Away.algebraMap_isUnit_iff f (S := P.obj (overBasic c.emb f)) (y := b)).mp h
    exact ((c.pt x).asIdeal.primeCompl.pow_mem hf n : f ^ n ∉ (c.pt x).asIdeal)
      (ht.symm ▸ (c.pt x).asIdeal.mul_mem_right t hb)

theorem represent (x : O) {z : E} (hz : z ∈ P.stalks x.val) :
    ∃ b a : B, b ∉ (c.pt x).asIdeal ∧ z * algebraMap B E b = algebraMap B E a := by
  obtain ⟨U, hu, s, rfl⟩ := hz
  obtain ⟨b, hb, i, him⟩ := basis c.emb x hu
  obtain ⟨n, a, _, he⟩ := c.present b him (P.res i s)
  have h : (overBasic c.emb b : Set Y).Nonempty := ⟨x.val, x, hb, rfl⟩
  refine ⟨b ^ n, a, (c.pt x).asIdeal.primeCompl.pow_mem hb n, ?_⟩
  have ha := congrArg (P.gen h) he
  rw [map_mul, P.compat, c.eval_basic, c.eval_basic] at ha
  exact ha

end Patch

namespace Cover
variable [∀ i, IsFractionRing (T i) E] (a : P.Cover T) (e : R ≃ₐ[K] P.obj O)

def toGerm (x : O) : R →ₐ[K] P.stalks x.val :=
  (germ P.stalks x).comp ((a.equiv O).toAlgHom.comp e.toAlgHom)

def affinization (x : O) : PrimeSpectrum R :=
  letI := local_of_cover a.charts a.cover
  ⟨(IsLocalRing.maximalIdeal (P.stalks x.val)).comap (a.toGerm e x), inferInstance⟩

theorem avoids (x : O) (r : R) :
    r ∉ (a.affinization e x).asIdeal ↔
    ∃ (W : Opens Y) (_ : x.val ∈ W) (i : W ≤ O), IsUnit (P.res i (e r)) := by
  let := local_of_cover a.charts a.cover
  exact IsLocalRing.notMem_maximalIdeal.trans (a.unit_iff (e r) x)

theorem continuous_affinization : Continuous (a.affinization e) := by
  apply isTopologicalBasis_basic_opens.continuous_iff.mpr
  rintro _ ⟨r, rfl⟩
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨W, hw, i, hu⟩ := (a.avoids e x r).mp hx
  exact ⟨Subtype.val ⁻¹' (W : Set Y), fun y hy => (a.avoids e y r).mpr ⟨W, hy, i, hu⟩,
    W.isOpen.preimage continuous_subtype_val, hw⟩

variable (c : P.Patch B O)

theorem contraction (x : O) :
    comap (e.symm.toAlgHom.comp c.coord).toRingHom (a.affinization e x) = c.pt x := by
  apply PrimeSpectrum.ext
  ext b
  apply not_iff_not.mp
  change e.symm (c.coord b) ∉ (a.affinization e x).asIdeal ↔ _
  rw [a.avoids, c.avoids, AlgEquiv.apply_symm_apply]

/-- Local fractions determine every prime above a point of the presentation. -/
theorem fibre (x : O) (p : PrimeSpectrum R)
    (hp : comap (e.symm.toAlgHom.comp c.coord).toRingHom p = c.pt x) :
    p = a.affinization e x := by
  let j := e.symm.toAlgHom.comp c.coord
  have hc (q : PrimeSpectrum R) (h : comap j.toRingHom q = c.pt x) (b : B) :
      j b ∈ q.asIdeal ↔ b ∈ (c.pt x).asIdeal := by
    rw [← h]; rfl
  apply PrimeSpectrum.ext
  ext r
  have hx : (O : Set Y).Nonempty := ⟨x.val, x.property⟩
  obtain ⟨b, t, hb, ht⟩ := c.represent x (show P.gen hx (e r) ∈ P.stalks x.val from
    ⟨O, x.property, e r, rfl⟩)
  have he : r * j b = j t := by
    apply e.injective
    apply a.gen_injective hx
    change P.gen hx (e (r * e.symm (c.coord b))) = P.gen hx (e (e.symm (c.coord t)))
    rwa [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, map_mul, c.value, c.value]
  have test (q : PrimeSpectrum R) (h : comap j.toRingHom q = c.pt x) :
      r ∈ q.asIdeal ↔ t ∈ (c.pt x).asIdeal := by
    rw [← hc q h t, ← he]
    exact ⟨q.asIdeal.mul_mem_right _, fun m => (q.isPrime.mem_or_mem m).resolve_right
      (fun m' => hb ((hc q h b).mp m'))⟩
  exact (test p hp).trans (test _ (a.contraction e c x)).symm

include c in
theorem open_affinization : Topology.IsOpenEmbedding (a.affinization e) := by
  let f := comap (e.symm.toAlgHom.comp c.coord).toRingHom
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap (a.continuous_affinization e)
  · intro x y h
    exact c.emb.injective ((a.contraction e c x).symm.trans
      ((congrArg f h).trans (a.contraction e c y)))
  intro U hu
  have eq : a.affinization e '' U = f ⁻¹' (c.pt '' U) := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (a.contraction e c x).symm⟩
    · rintro ⟨x, hx, he⟩
      exact ⟨x, hx, (a.fibre e c x p he.symm).symm⟩
  rw [eq]
  exact (c.emb.isOpenMap U hu).preimage (continuous_comap _)

variable [Algebra R E] [IsScalarTower K R E]
    (he : ∀ h : (O : Set Y).Nonempty, ∀ r : R, P.gen h (e r) = algebraMap R E r)

include he in
omit [IsScalarTower K R E] in
theorem value_germ (x : O) (r : R) :
    (a.toGerm e x r : E) = algebraMap R E r := he ⟨x.val, x.property⟩ r

include c he in
theorem affinization_rings [IsFractionRing R E] (x : O) :
    P.stalks x.val = Base.rings K R E (a.affinization e x) := by
  ext z
  rw [Base.mem_iff]
  constructor
  · intro hz
    obtain ⟨b, t, hb, ht⟩ := c.represent x hz
    have h (b : B) : algebraMap R E (e.symm (c.coord b)) = algebraMap B E b := by
      rw [← he ⟨x.val, x.property⟩, AlgEquiv.apply_symm_apply]
      exact c.value _ b
    refine ⟨e.symm (c.coord b), e.symm (c.coord t), ?_, by rwa [h, h]⟩
    rw [a.avoids, AlgEquiv.apply_symm_apply, ← c.avoids]
    exact hb
  · rintro ⟨b, t, hb, ht⟩
    let := local_of_cover a.charts a.cover
    have hu : IsUnit (a.toGerm e x b) := IsLocalRing.notMem_maximalIdeal.mp hb
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have h : algebraMap R E b * v.val = 1 := by
      rw [← a.value_germ e he x]
      exact congrArg Subtype.val hv
    have hz : z = (a.toGerm e x t : E) * v.val := by
      rw [a.value_germ e he, ← ht, mul_assoc, h, mul_one]
    exact hz.symm ▸ (P.stalks x.val).mul_mem (a.toGerm e x t).property v.property

/-- The affine presentation and the global coordinate isomorphism supply
the exact open chart used in the descent theorem. -/
def quasiAffine [IsFractionRing R E] (e : R ≃ₐ[K] P.obj O) (c : P.Patch B O)
    (he : ∀ h : (O : Set Y).Nonempty, ∀ r : R, P.gen h (e r) = algebraMap R E r) :
    P.Patch R O where
  pt := a.affinization e
  emb := a.open_affinization e c
  coord := e.toAlgHom
  value := he
  principal b hb := by
    let o : Identification P.stalks (Base.rings K R E) O :=
      ⟨a.affinization e, a.open_affinization e c, a.affinization_rings e c he⟩
    let i := overBasic_le o.emb b
    let U := overBasic o.emb b
    let := ((P.res i).comp e.toAlgHom).toRingHom.toAlgebra
    let := (baseOn o.regular i).toRingHom.toAlgebra
    let : IsLocalization.Away b (Sec P.stalks U) := o.orbitOpen.principal b hb
    have h (r : R) : a.equiv U (P.res i (e r)) = baseOn o.regular i r := by
      rw [a.natural]
      exact sec_ext fun x => he ⟨x.val, i x.property⟩ r
    let f : P.obj U ≃ₐ[R] Sec P.stalks U :=
      AlgEquiv.ofRingEquiv (f := (a.equiv U).toRingEquiv) h
    exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers b) f.symm

include a e c he in
omit [IsScalarTower K R E] in
/-- On a nonempty quasi-affine open the algebra of global functions
already has the ambient function field. No fraction hypothesis on B. -/
theorem quasiAffine_fraction (ho : (O : Set Y).Nonempty) : IsFractionRing R E := by
  have inj : Function.Injective (algebraMap R E) := by
    intro r s h
    apply e.injective
    apply a.gen_injective ho
    rwa [he, he]
  let := (faithfulSMul_iff_algebraMap_injective R E).mpr inj
  apply IsFractionRing.of_field
  intro z
  obtain ⟨y, hy⟩ := ho
  obtain ⟨i, p, rfl⟩ := a.cover y
  let x : O := ⟨(a.charts i).pt ⊥, (a.charts i).generic_mem p hy⟩
  have hz : z ∈ P.stalks x.val := by
    obtain ⟨u, v, hv, h⟩ := IsFractionRing.div_surjective (T i) z
    have hv' : (v : E) ≠ 0 :=
      (IsLocalization.map_units E (⟨v, hv⟩ : nonZeroDivisors (T i))).ne_zero
    refine ((a.charts i).localRing ⊥ _).mpr ⟨v, u, ?_, ?_⟩
    · exact mem_nonZeroDivisors_iff_ne_zero.mp hv
    · rw [← h]
      exact div_mul_cancel₀ _ hv'
  obtain ⟨b, t, hb, ht⟩ := c.represent x hz
  have h (b : B) : algebraMap R E (e.symm (c.coord b)) = algebraMap B E b := by
    rw [← he ⟨x.val, x.property⟩, AlgEquiv.apply_symm_apply]
    exact c.value _ b
  have hn : e.symm (c.coord b) ∉ (a.affinization e x).asIdeal := by
    rwa [a.avoids, AlgEquiv.apply_symm_apply, ← c.avoids]
  have hne : e.symm (c.coord b) ≠ 0 := fun heq => hn (heq.symm ▸ (a.affinization e x).asIdeal.zero_mem)
  refine ⟨e.symm (c.coord t), e.symm (c.coord b), (eq_div_iff ((map_ne_zero_iff _ inj).mpr hne)).mpr ?_⟩
  rwa [h, h]

end Cover
end
end Char2Atlas.GivenSheaf
