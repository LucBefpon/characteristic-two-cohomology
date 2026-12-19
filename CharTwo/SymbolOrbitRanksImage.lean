import CharTwo.SymbolOrbitRanksIndex

/-! # The image of opposition inside the self-dual character lattice -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
set_option autoImplicit false
open Matrix
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} (d : F.Data)
open OrbitLattice

/-- The subgroup of self-dual characters that are integral differences a − w₀a. -/
def orbitImage : Submodule ℤ d.Γ :=
  (LinearMap.range (LinearMap.id - d.w₀.toLinearMap)).comap d.Γ.subtype

theorem mem_orbitImage (x : d.Γ) :
    x ∈ d.orbitImage ↔ ∃ a : F.P, a - d.w₀ a = x.val := Iff.rfl

theorem orbitImage_map (hw : d.InvolutiveLongest) :
    d.orbitImage.map d.Γ.subtype = LinearMap.range (LinearMap.id - d.w₀.toLinearMap) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy
  · rintro ⟨a,rfl⟩
    exact ⟨⟨_,hw.image a⟩,⟨a,rfl⟩,rfl⟩

theorem doubles_le_orbitImage : doubles d.Γ ≤ d.orbitImage := by
  intro x hx
  obtain ⟨γ,rfl⟩ := (mem_doubles _ x).mp hx
  refine ⟨γ.val,?_⟩
  change γ.val - d.w₀ γ.val = γ.val + γ.val
  rw [sub_eq_add_neg,← (d.mem_Γ _).mp γ.property]

theorem orbit_saturated (x : F.P) : x + x ∈ d.Γ ↔ x ∈ d.Γ := by
  refine ⟨?_,fun h => d.Γ.add_mem h h⟩
  rw [d.mem_Γ,d.mem_Γ,map_add,neg_add]
  intro h
  funext i
  have hi := congrFun h i
  simp only [Pi.add_apply] at hi
  omega

theorem doubles_comap : (doubles F.P).comap d.Γ.subtype = doubles d.Γ := by
  ext x
  change x.val ∈ doubles F.P ↔ x ∈ doubles d.Γ
  rw [mem_doubles,mem_doubles]
  constructor
  · rintro ⟨y,hy⟩
    have h : y + y ∈ d.Γ := hy ▸ x.property
    exact ⟨⟨y,(d.orbit_saturated y).mp h⟩,Subtype.ext hy⟩
  · rintro ⟨y,rfl⟩
    exact ⟨y.val,rfl⟩

theorem gamma_reduction (γ : d.Γ) : reduce γ.val = 0 ↔ γ ∈ doubles d.Γ := by
  rw [← d.doubles_comap,reduce_zero]
  exact (mem_doubles F.P γ.val).symm

/-- The ordinary opposition matrix modulo two is the map on the literal quotient P/2P. -/
theorem orbitOpp_quotient (x : F.P) :
    let e := reduceEquiv F.P (LinearEquiv.refl ℤ F.P)
    d.orbitOpp (ZMod 2) (e (Submodule.Quotient.mk x)) =
      e (Submodule.Quotient.mk (x - d.w₀ x)) :=
  d.orbitOpp_cast (ZMod 2) x

end CharTwo.AffineGroup.Flag.Data
