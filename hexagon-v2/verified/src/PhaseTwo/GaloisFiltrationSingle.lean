import PhaseTwo.GaloisFiltrationCut
import PhaseTwo.GaloisFiltrationFactor

/-! # Inserting one orbit and recognizing its exact subquotient -/

noncomputable section
namespace PhaseTwo.GaloisFiltration
open CharTwo CharTwo.AffineGroup CohomologyHeight HeightKernel
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 580000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {H : AffineGroup K A} {U : Increasing K R} {X : H.AlgebraAction R}
    {Y : H.AlgebraAction U.Gr} {D : ℕ → Submodule K R}
    {E I : Type} [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
variable (b : Basis U X Y D) (r : Columns U Y D E I)
open scoped Classical

theorem Columns.off_piece {a c : r.s.Index} (hc : c ≠ a)
    {z : U.Gr} (hz : z ∈ r.s.piece a) : r.s.projection c z = 0 := by
  obtain ⟨x,rfl⟩ := hz
  exact LinearMap.congr_fun (r.s.projection_orth hc) x

theorem Columns.pure_cut {a : r.s.Index} {x : U.space (r.height a)}
    (hx : x.val ∈ D (r.degree a)) (hx' : U.term (r.height a) x ∈ r.s.piece a)
    {S : Finset r.s.Index} (ha : a ∈ S) :
    x.val ∈ r.cut (r.degree a) (r.height a) S :=
  ⟨hx,x.property,fun c hc => r.off_piece (fun he : c = a => hc (he.symm ▸ ha)) hx'⟩

def Columns.symbol (q : ℕ) (m : ℤ) (S : Finset r.s.Index) : r.cut q m S →ₗ[K] U.Gr :=
  (U.term m).comp (Submodule.inclusion (le_trans (r.cut_le q m S) inf_le_right))

def Columns.single (S : Finset r.s.Index) (a : r.s.Index) (ha : a ∉ S) :
    Factor X.rep Y.rep (r.cut (r.degree a) (r.height a) S)
      (r.cut (r.degree a) (r.height a) (insert a S)) (r.s.piece a) where
  le := r.cut_mono _ _ (Finset.subset_insert _ _)
  stable := r.cut_stable b _ _ _
  map := (r.s.projection a).rangeRestrict.comp (r.symbol _ _ _)
  onto := by
    intro z
    obtain ⟨x,hx,he⟩ := r.lift a z.property
    have hm := r.pure_cut hx (he.symm ▸ z.property) (Finset.mem_insert_self a S)
    refine ⟨⟨x.val,hm⟩,Subtype.ext ?_⟩
    change r.s.projection a (U.term (r.height a) x) = z.val
    rw [he]
    exact (r.s.mem_piece _ _).mp z.property
  ker := by
    rintro ⟨x,hx,hm,hc⟩
    constructor
    · intro hz
      have he : r.s.projection a (U.term (r.height a) ⟨x,hm⟩) = 0 := congrArg Subtype.val hz
      refine ⟨hx,hm,fun j hj => ?_⟩
      by_cases h : j = a
      · subst j
        exact he
      exact hc j (fun e => (Finset.mem_insert.mp e).elim h hj)
    rintro ⟨_,_,he⟩
    exact Subtype.ext (he a ha)
  act := by
    intro u x
    let t : U.space (r.height a) := ⟨x.val,(r.cut_le _ _ _ x.property).2⟩
    obtain ⟨hy,he⟩ := b.induced (r.height a) t u
    change r.s.projection a (U.term (r.height a) ⟨X.rep.action u t.val,hy⟩) =
      Y.rep.action u (r.s.projection a (U.term (r.height a) t))
    rw [← he,r.read]

end PhaseTwo.GaloisFiltration
