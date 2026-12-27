import PhaseTwo.CoverCommutatorUniversal

/-!
# Pointwise lifting for perfect groups

If an abstract perfect group acts through the target of a central isogeny,
every prescribed homomorphic lift after an arbitrary scalar map lifts
element by element before that scalar map. This applies in particular to
reduction modulo any ideal, with no restriction on the quotient.
-/
namespace PhaseTwo.CoverCommutator
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
open scoped TensorProduct commutatorElement
set_option autoImplicit false
set_option maxHeartbeats 440000

variable {K A B R S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {Y : AffineGroup K B} {π : Y.Hom G}

variable {P : Type*} [Group P]

theorem unique (hπ : CentralIsogeny π) (hp : _root_.commutator P = ⊤)
    {u v : P →* Y.Point R} (huv : ∀ x, π.point (u x) = π.point (v x)) : u = v := by
  have hu : _root_.commutator P ≤ u.eqLocus v := by
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    change u ⁅x,y⁆ = v ⁅x,y⁆
    rw [map_commutatorElement,map_commutatorElement]
    exact unchanged hπ (huv x) (huv y)
  rw [hp] at hu
  exact MonoidHom.ext fun x => hu (Subgroup.mem_top x)

theorem lift_commutator (hπ : CentralIsogeny π) (e : R →ₐ[K] S)
    (g : P →* G.Point R) (f : P →* Y.Point S)
    (hf : ∀ x, π.point (f x) = Point.extend e (g x)) {x : P}
    (hx : x ∈ _root_.commutator P) :
    ∃ t : Y.Point R, π.point t = g x ∧ Point.extend e t = f x := by
  let H : Subgroup P :=
    { carrier := {p | ∃ t : Y.Point R, π.point t = g p ∧ Point.extend e t = f p}
      one_mem' := ⟨1,by rw [map_one,map_one],by rw [map_one,map_one]⟩
      mul_mem' := by
        rintro x y ⟨u,hu,hy⟩ ⟨v,hv,hw⟩
        exact ⟨u*v,by rw [map_mul,map_mul,hu,hv],by rw [map_mul,map_mul,hy,hw]⟩
      inv_mem' := by
        rintro x ⟨u,hu,hy⟩
        exact ⟨u⁻¹,by rw [map_inv,map_inv,hu],by rw [map_inv,map_inv,hy]⟩ }
  have h : _root_.commutator P ≤ H := by
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    refine ⟨bracket hπ (g x) (g y),?_,?_⟩
    · rw [map_commutatorElement,bracket_over]
    rw [map_commutatorElement]
    exact bracket_lift hπ e (hf x) (hf y)
  exact h hx

theorem lift_map (hπ : CentralIsogeny π) (hp : _root_.commutator P = ⊤)
    (e : R →ₐ[K] S) (g : P →* G.Point R) (f : P →* Y.Point S)
    (hf : ∀ x, π.point (f x) = Point.extend e (g x)) (x : P) :
    ∃ t : Y.Point R, π.point t = g x ∧ Point.extend e t = f x :=
  lift_commutator hπ e g f hf (by rw [hp]; exact Subgroup.mem_top x)

theorem lift (hπ : CentralIsogeny π) (hp : _root_.commutator P = ⊤)
    (I : Ideal R) (g : P →* G.Point R) (f : P →* Y.Point (R ⧸ I))
    (hf : ∀ x, π.point (f x) = Point.extend (Ideal.Quotient.mkₐ K I) (g x)) (x : P) :
    ∃ t : Y.Point R, π.point t = g x ∧ Point.extend (Ideal.Quotient.mkₐ K I) t = f x :=
  lift_map hπ hp _ g f hf x


end
end PhaseTwo.CoverCommutator
