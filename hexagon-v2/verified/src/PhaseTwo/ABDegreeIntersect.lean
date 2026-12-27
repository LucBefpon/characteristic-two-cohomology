import PhaseTwo.ABDegreeSeries

/-! # Intersecting a finite filtration with the kernel of a quotient -/

namespace PhaseTwo.ABDegree
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol CharTwo.AffineGroup.Flag.Data
open CharTwo.ExtensionA204.OrbitAndOrdinary
open LeviCheck
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A M : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {L : AffineGroup K A} {F : L.Flag}
    {d : F.Data} {V : L.Representation M}
    {P Q S T U : Submodule K M} {μ : F.P}


/-- Intersecting with a stable subspace leaves the section of a good step
unchanged provided the subspace surjects onto that section. -/
theorem Link.intersect (h : Link d V S T) (hs : Weights.Stable V.onPoints U)
    (hu : ∀ x ∈ T, ∃ y ∈ S, x - y ∈ U) : Link d V (S ⊓ U) (T ⊓ U) := by
  obtain ⟨hle,ht,hq⟩ := h
  have he : Weights.Stable V.onPoints (T ⊓ U) :=
    fun g x hx => ⟨ht g x hx.1,hs g x hx.2⟩
  refine ⟨inf_le_inf_right _ hle,he,?_⟩
  rcases hq with h | ⟨a,ha,f,honto,hker,hact⟩
  · exact Or.inl (congrArg (· ⊓ U) h)
  let inc : (T ⊓ U : Submodule K M) →ₗ[K] T := Submodule.inclusion inf_le_left
  refine Or.inr ⟨a,ha,f.comp inc,?_,?_,fun g x => hact g (inc x)⟩
  · intro z
    obtain ⟨x,rfl⟩ := honto z
    obtain ⟨y,hy,hxy⟩ := hu x x.property
    let y' : T := ⟨y,hle hy⟩
    refine ⟨⟨x-y',⟨(x-y').property,hxy⟩⟩,?_⟩
    change f (x-y') = f x
    rw [map_sub,(hker y').mpr hy,sub_zero]
  intro x
  rw [LinearMap.comp_apply,hker]
  exact ⟨fun h => ⟨h,x.property.2⟩, fun h => h.1⟩

theorem Series.intersect (h : Series d V P Q) (hs : Weights.Stable V.onPoints U)
    (hu : ∀ x ∈ Q, ∃ y ∈ P, x - y ∈ U) :
    Series d V (P ⊓ U) (Q ⊓ U) := by
  refine series_induction (C := fun T => (∀ x ∈ T, ∃ y ∈ P, x - y ∈ U) →
    Series d V (P ⊓ U) (T ⊓ U)) h (fun _ => CharTwo.Chain.refl _) ?_ hu
  intro S T c ih hST hT
  refine (ih (fun x hx => hT x (hST.1 hx))).snoc (Link.intersect hST hs ?_)
  intro x hx
  obtain ⟨y,hy,hxy⟩ := hT x hx
  exact ⟨y,Series.le c hy,hxy⟩

theorem Series.cut (h : Series d V ⊥ P) (h' : Series d V Q T)
    (hs : Weights.Stable V.onPoints U) (hp : Q ⊓ U = P)
    (hu : ∀ x ∈ T, ∃ y ∈ Q, x - y ∈ U) : Series d V ⊥ (T ⊓ U) := by
  have e := h'.intersect hs hu
  rw [hp] at e
  exact h.trans e


end
end PhaseTwo.ABDegree
