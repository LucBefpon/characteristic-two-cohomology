import QuotAtlasBasis

/-! Recover the map to the target function field and the stalks using
only the localization maps on the chosen basis. -/
namespace QuotAtlas.PieceMaps
open TopologicalSpace PrimeSpectrum Char2Atlas
noncomputable section
set_option autoImplicit false

variable {K R E Y ι : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    [TopologicalSpace Y] {O : Opens Y} {U : Set R} {P : GivenSheaf K E Y}
    {w : O ≃ₜ zariski U} (c : PieceMaps P w) (hu : (zariski U : Set (PrimeSpectrum R)).Nonempty)

def scalar : R →ₐ[K] E :=
  let h := piece_nonempty w hu
  (P.gen h.choose_spec).comp (c.map h.choose)

variable [PreirreducibleSpace Y]

theorem value (i : U × R) (hi : (piece w i : Set Y).Nonempty) (r : R) :
    P.gen hi (c.map i r) = c.scalar hu r := by
  let h := piece_nonempty w hu
  let j := h.choose
  have hd := (preirreducibleSpace_iff_open_dense Y).mp inferInstance (piece w j).isOpen h.choose_spec
  have he : (↑(piece w i ⊓ piece w j) : Set Y).Nonempty :=
    hd.inter_open_nonempty _ (piece w i).isOpen hi
  exact (P.compat inf_le_left he (c.map i r)).symm.trans
    ((congrArg (P.gen he) (c.agree i j r)).trans (P.compat inf_le_right he (c.map j r)))

theorem germ_fraction (x : O) (z : E) (hz : z ∈ P.stalks x.val) :
    ∃ b a : R, b ∉ (primeAt w x).asIdeal ∧ z * c.scalar hu b = c.scalar hu a := by
  obtain ⟨V,hv,t,rfl⟩ := hz
  obtain ⟨i,hi,j⟩ := piece_basis w x hv
  have h : (piece w i : Set Y).Nonempty := ⟨x.val,hi⟩
  let := (c.map i).toRingHom.toAlgebra
  let : IsLocalization.Away (basicFactor i) (P.obj (piece w i)) := c.localizes i
  obtain ⟨n,a,he⟩ := IsLocalization.Away.surj (basicFactor i) (P.res j t)
  rw [←map_pow] at he
  have he' : P.res j t * c.map i ((basicFactor i)^n) = c.map i a := he
  refine ⟨(basicFactor i)^n,a,(primeAt w x).asIdeal.primeCompl.pow_mem
    ((piece_mem w i x).mp hi) n,?_⟩
  have e := congrArg (P.gen h) he'
  rw [map_mul,P.compat,c.value hu,c.value hu] at e
  exact e

theorem germ_of_fraction (x : O) (z : E) (b a : R) (hb : b ∉ (primeAt w x).asIdeal)
    (hz : z * c.scalar hu b = c.scalar hu a) : z ∈ P.stalks x.val := by
  obtain ⟨s,hs,hn⟩ := (mem_zariski _).mp (w x).property
  let i : U × R := (⟨s,hs⟩,b)
  have hi : x.val ∈ piece w i := by
    apply (piece_mem w i x).mpr
    rw [basicFactor,basicOpen_mul]
    exact ⟨hn,hb⟩
  have h : (piece w i : Set Y).Nonempty := ⟨x.val,hi⟩
  obtain ⟨v,hv⟩ := (c.unit_on i (basicOpen_mul_le_right s b)).exists_right_inv
  have h1 := congrArg (P.gen h) hv
  rw [map_mul,map_one,c.value hu] at h1
  refine ⟨piece w i,hi,c.map i a * v,?_⟩
  change P.gen h (c.map i a * v) = z
  rw [map_mul,c.value hu,←hz,mul_assoc,h1,mul_one]

theorem stalk_formula (x : O) (z : E) :
    z ∈ P.stalks x.val ↔ ∃ b a : R, b ∉ (primeAt w x).asIdeal ∧
      z * c.scalar hu b = c.scalar hu a := by
  refine ⟨c.germ_fraction hu x z,?_⟩
  rintro ⟨b,a,hb,hz⟩
  exact c.germ_of_fraction hu x z b a hb hz

variable {T : ι → Subalgebra K E} [∀ i, IsFractionRing (T i) E] (a : P.Cover T)

include a in
theorem scalar_injective [IsDomain R] : Function.Injective (c.scalar hu) := by
  obtain ⟨i,x,hx⟩ := piece_nonempty w hu
  have hn : basicFactor i ≠ 0 := by
    have h := (piece_mem w i ⟨x,piece_le w i hx⟩).mp hx
    intro he
    rw [he,basicOpen_zero] at h
    exact h
  let := (c.map i).toRingHom.toAlgebra
  let : IsLocalization.Away (basicFactor i) (P.obj (piece w i)) := c.localizes i
  have inj : Function.Injective (c.map i) := IsLocalization.injective (P.obj (piece w i))
    (powers_le_nonZeroDivisors_of_noZeroDivisors hn)
  intro u v h
  apply inj
  apply a.gen_injective ⟨x,hx⟩
  exact (c.value hu i ⟨x,hx⟩ u).trans (h.trans (c.value hu i ⟨x,hx⟩ v).symm)

#print axioms stalk_formula
#print axioms scalar_injective

end
end QuotAtlas.PieceMaps
