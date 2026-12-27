import PhaseTwo.ManuscriptLateCentralLift
import PhaseTwo.ManuscriptLateConstantRank

/-! # Corollary on translations, comparing the closed fibers

Choosing a ground-field lift of an involution identifies the entire
fiber scheme with the two-torsion in the kernel. Changing the chosen
lift gives isomorphisms of fiber rings, including nilpotents.
-/
namespace PhaseTwo.ManuscriptLate.LocusDescent
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
open PhaseTwo.DerivedCover
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing R] [Algebra K R] {L : AffineGroup K A} {G : AffineGroup K B} {π : L.Hom G}

def point (π : L.Hom G) (y : G.Involutions →ₐ[K] K) :
    L.Point (fiberRing π.pullI y) :=
  Point.extend (fiberQuot π.pullI y) L.universalI

theorem point_ext (π : L.Hom G) (y : G.Involutions →ₐ[K] K)
    {l r : fiberRing π.pullI y →ₐ[K] R}
    (h : Point.extend l (point π y) = Point.extend r (point π y)) : l = r := by
  apply AlgHom.ext
  intro b
  obtain ⟨c,rfl⟩ := fiberQuot_surjective π.pullI y b
  obtain ⟨a,rfl⟩ := Inversion.restrict_surjective L.σ c
  exact congrArg (fun t => t.eval a) h

theorem projects (π : L.Hom G) (y : G.Involutions →ₐ[K] K) :
    π.point (point π y) = base _ (Point.extend y G.universalI) := by
  apply Point.ext
  apply AlgHom.ext
  intro b
  exact fiberQuot_apply π.pullI y (Inversion.restrict G.σ b)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
  {x y : G.Involutions →ₐ[K] K} {a b : L.Point K}

theorem move (hs : Semisimple L) (hc : SimplyConnected L) (hπ : CentralIsogeny π)
    (ha : a^2 = 1) (hx : π.point a = Point.extend x G.universalI)
    (hb : b^2 = 1) (hy : π.point b = Point.extend y G.universalI) :
    ∃ p : fiberRing π.pullI y →ₐ[K] fiberRing π.pullI x,
      Point.extend p (point π y) = point π x * (base _ a)⁻¹ * base _ b := by
  let R := fiberRing π.pullI x
  have h₁ : (point π x)^2 = 1 := by rw [point,← map_pow,L.universalI_sq,map_one]
  have h₂ : (base R a)^2 = 1 := by rw [base,← map_pow,ha,map_one]
  have h₃ : π.point (point π x) = π.point (base R a) := by
    rw [projects,← hx]
    rfl
  obtain ⟨hk,ht⟩ := difference hπ h₁ h₂ h₃
  have hv : OnLocus (base R b) := ⟨(Algebra.ofId K R).comp (involutionEval b hb),rfl⟩
  obtain ⟨f,hf⟩ := translate_point hs hc (central_kernel hπ hk) ht hv
  have he : (Algebra.ofId K R).comp y = f.comp π.pullI := by
    apply AlgHom.ext
    intro w
    obtain ⟨c,rfl⟩ := Inversion.restrict_surjective G.σ w
    have hp : π.point (point π x * (base R a)⁻¹ * base R b) =
        base R (Point.extend y G.universalI) := by
      rw [map_mul,hk,one_mul,← hy]
      rfl
    change _ = (f.comp (Inversion.restrict L.σ)) (π.pull c)
    rw [hf]
    exact congrArg (fun t => t.eval c) hp.symm
  obtain ⟨p,⟨_,hp⟩,_⟩ := (fiberCartesian π.pullI y).lift (Algebra.ofId K R) f he
  refine ⟨p,Point.ext ?_⟩
  rw [← hf,← hp]
  rfl

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem move_comp {p : fiberRing π.pullI y →ₐ[K] fiberRing π.pullI x}
    {q : fiberRing π.pullI x →ₐ[K] fiberRing π.pullI y}
    (hp : Point.extend p (point π y) = point π x * (base _ a)⁻¹ * base _ b)
    (hq : Point.extend q (point π x) = point π y * (base _ b)⁻¹ * base _ a) :
    p.comp q = AlgHom.id K (fiberRing π.pullI x) := by
  apply point_ext π x
  change Point.extend p (Point.extend q (point π x)) = point π x
  rw [hq,map_mul,map_mul,map_inv,extend_base,extend_base,hp,mul_inv_cancel_right,
    inv_mul_cancel_right]

theorem fiber_equiv (hs : Semisimple L) (hc : SimplyConnected L) (hπ : CentralIsogeny π)
    (x y : G.Involutions →ₐ[K] K) :
    Nonempty (fiberRing π.pullI x ≃ₐ[K] fiberRing π.pullI y) := by
  obtain ⟨a,ha,hx⟩ := lift hs.reductive hπ ((G.involutionPoints x).property)
  obtain ⟨b,hb,hy⟩ := lift hs.reductive hπ ((G.involutionPoints y).property)
  obtain ⟨p,hp⟩ := move hs hc hπ (x := x) (y := y) ha hx hb hy
  obtain ⟨q,hq⟩ := move hs hc hπ (x := y) (y := x) hb hy ha hx
  exact ⟨AlgEquiv.ofAlgHom q p (move_comp hq hp) (move_comp hp hq)⟩

end
end PhaseTwo.ManuscriptLate.LocusDescent
