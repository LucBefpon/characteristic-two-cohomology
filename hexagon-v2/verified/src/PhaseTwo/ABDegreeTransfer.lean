import PhaseTwo.ABDegreeRational

/-! # Good filtrations inside the actual homogeneous subrepresentations -/

namespace PhaseTwo.ABDegree
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.AffineGroup.Flag
open CharTwo.ExtensionA204.OrbitAndOrdinary
open LeviCheck
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A M : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {L : AffineGroup K A} {F : L.Flag}
    {d : F.Data} {V : L.Representation M}
    {P Q S T U : Submodule K M} {μ : F.P}


variable {N : Type} [AddCommGroup N] [Module K N] {W : L.Representation N}

theorem Link.preimage (h : Link d V S T) (p : N →ₗ[K] M)
    (he : ∀ g x, p (W.onPoints g x) = V.onPoints g (p x))
    (hr : T ≤ LinearMap.range p) : Link d W (S.comap p) (T.comap p) := by
  obtain ⟨hle,ht,hq⟩ := h
  have hu : Weights.Stable W.onPoints (T.comap p) := by
    intro g x hx
    rw [Submodule.mem_comap,he]
    exact ht g _ hx
  refine ⟨Submodule.comap_mono hle,hu,?_⟩
  rcases hq with e | ⟨a,ha,q,hq,hker,hact⟩
  · exact Or.inl (congrArg (fun t : Submodule K M => t.comap p) e)
  let i : T.comap p →ₗ[K] T := (p.domRestrict _).codRestrict _ fun x => x.property
  refine Or.inr ⟨a,ha,q.comp i,?_,fun x => hker (i x),?_⟩
  · intro z
    obtain ⟨x,rfl⟩ := hq z
    obtain ⟨y,hy⟩ := hr x.property
    have hy' : y ∈ T.comap p := by rw [Submodule.mem_comap,hy]; exact x.property
    exact ⟨⟨y,hy'⟩,congrArg q (Subtype.ext hy)⟩
  intro g x
  exact (congrArg q (Subtype.ext (he g x.val))).trans (hact g (i x))

theorem Series.preimage (h : Series d V ⊥ S) (p : N →ₗ[K] M) (hp : Function.Injective p)
    (he : ∀ g x, p (W.onPoints g x) = V.onPoints g (p x))
    (hr : S ≤ LinearMap.range p) : Series d W ⊥ (S.comap p) := by
  refine series_induction (C := fun T => T ≤ LinearMap.range p →
    Series d W ⊥ (T.comap p)) h ?_ ?_ hr
  · intro _
    rw [Submodule.comap_bot,LinearMap.ker_eq_bot.mpr hp]
    exact CharTwo.Chain.refl _
  intro X Y _ ih hs hY
  exact (ih (le_trans hs.1 hY)).snoc (Link.preimage hs p he hY)

def induced (sep : L.separating) (V : L.Representation M) (S : Submodule K M)
    (hs : Weights.Stable V.onPoints S) : L.Representation S :=
  (Representation.induce V S.subtype S.subtype_injective fun u x => by
    rw [Submodule.range_subtype]
    exact Representation.stable_of_points sep V S hs x.property u).choose

omit [IsAlgClosed K] in
theorem induced_subtype (sep : L.separating) (hs : Weights.Stable V.onPoints S) :
    (induced sep V S hs).Intertwines V S.subtype :=
  (Representation.induce V S.subtype S.subtype_injective fun u x => by
    rw [Submodule.range_subtype]
    exact Representation.stable_of_points sep V S hs x.property u).choose_spec

omit [IsAlgClosed K] in
theorem induced_points (sep : L.separating) (hs : Weights.Stable V.onPoints S)
    (g : L.Point K) (x : S) :
    S.subtype ((induced sep V S hs).onPoints g x) = V.onPoints g (S.subtype x) :=
  ((Representation.intertwines_points sep _ _ _).mp (induced_subtype sep hs) g x).symm

theorem Series.subtype (h : Series d V ⊥ S) (sep : L.separating)
    (hs : Weights.Stable V.onPoints S) :
    Series d (induced sep V S hs) ⊥ ⊤ := by
  have e := h.preimage S.subtype S.subtype_injective (induced_points sep hs)
    (Submodule.range_subtype S).ge
  rwa [Submodule.comap_subtype_self] at e


end
end PhaseTwo.ABDegree
