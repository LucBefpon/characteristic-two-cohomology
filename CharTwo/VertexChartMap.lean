import CharTwo.VertexRelocalize

/-!
# The canonical cochain map from a ring to its punctured sections

This map is induced by the ring homomorphism `R → S`. In positive columns
it is an isomorphism. Column zero is intentionally excluded here.
-/

noncomputable section
namespace CharTwo.Vertex.Cover

set_option autoImplicit false
variable {R ι : Type} [CommRing R] [DecidableEq ι]
    (r : ι → R) {s t : Finset ι}

/-- Defining functions of the same cover, viewed in the section ring. -/
def images (i : ι) : sections r := res r (r i)

theorem images_prod (s : Finset ι) :
    ∏ i ∈ s, images r i = res r (∏ i ∈ s, r i) := (map_prod _ _ _).symm

theorem unit_images (s : Finset ι) : IsUnit ((loc (images r) s).comp (res r) (∏ i ∈ s, r i)) := by
  rw [RingHom.comp_apply, ← images_prod]
  exact chart_unit (images r) s

/-- The natural map on a single chart, defined even for the empty index set. -/
def forward (s : Finset ι) : Chart r s →+* Chart (images r) s :=
  IsLocalization.Away.lift _ (unit_images r s)

@[simp] theorem forward_loc (s : Finset ι) (a : R) :
    forward r s (loc r s a) = loc (images r) s (res r a) :=
  IsLocalization.Away.lift_eq _ _ _

theorem forward_change (hst : s ⊆ t) (a : Chart r s) :
    forward r t (change r hst a) = change (images r) hst (forward r s a) := by
  have he : (forward r t).comp (change r hst) =
      (change (images r) hst).comp (forward r s) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (∏ i ∈ s, r i))
    apply RingHom.ext
    intro x
    change forward r t (change r hst (loc r s x)) =
      change (images r) hst (forward r s (loc r s x))
    rw [change_loc,forward_loc,forward_loc,change_loc]
  exact DFunLike.congr_fun he a

/-- The induced map of augmented Čech complexes. -/
def push : Family r →+ Family (images r) :=
  AddMonoidHom.mk' (fun a s => forward r s (a s)) fun _ _ =>
    funext fun _ => map_add _ _ _

@[simp] theorem push_apply (a : Family r) (s : Finset ι) :
    push r a s = forward r s (a s) := rfl

theorem push_coboundary (a : Family r) :
    push r (coboundary r a) = coboundary (images r) (push r a) := by
  funext s
  rw [push_apply,coboundary_apply,coboundary_apply,map_sum]
  exact Finset.sum_congr rfl fun i _ => forward_change r (Finset.erase_subset i s) _

variable [Fintype ι]

theorem onOpen_images (hs : s.Nonempty) :
    letI := (onOpen r hs).toAlgebra
    IsLocalization.Away (∏ i ∈ s, images r i) (Chart r s) := by
  rw [images_prod]
  exact onOpen_isLocalization r hs

/-- Identification of the two localized rings on nonempty intersections. -/
def chartEquiv (hs : s.Nonempty) : Chart r s ≃+* Chart (images r) s :=
  letI := (onOpen r hs).toAlgebra
  letI : IsLocalization.Away (∏ i ∈ s, images r i) (Chart r s) := onOpen_images r hs
  (IsLocalization.algEquiv (Submonoid.powers (∏ i ∈ s, images r i))
    (Chart r s) (Chart (images r) s)).toRingEquiv

theorem chartEquiv_onOpen (hs : s.Nonempty) (x : sections r) :
    chartEquiv r hs (onOpen r hs x) = loc (images r) s x := by
  let := (onOpen r hs).toAlgebra
  let : IsLocalization.Away (∏ i ∈ s, images r i) (Chart r s) := onOpen_images r hs
  exact (IsLocalization.algEquiv (Submonoid.powers (∏ i ∈ s, images r i))
    (Chart r s) (Chart (images r) s)).commutes x

theorem forward_eq (hs : s.Nonempty) :
    forward r s = (chartEquiv r hs).toRingHom := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (∏ i ∈ s, r i))
  apply RingHom.ext
  intro a
  change forward r s (loc r s a) = chartEquiv r hs (loc r s a)
  rw [forward_loc, ← onOpen_res r hs, chartEquiv_onOpen]

theorem forward_onOpen (hs : s.Nonempty) (x : sections r) :
    forward r s (onOpen r hs x) = loc (images r) s x := by
  rw [forward_eq r hs]
  exact chartEquiv_onOpen r hs x

theorem forward_bijective (hs : s.Nonempty) : Function.Bijective (forward r s) := by
  rw [forward_eq r hs]
  exact (chartEquiv r hs).bijective

end CharTwo.Vertex.Cover
