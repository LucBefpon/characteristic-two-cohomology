import PhaseTwo.ManuscriptAtlasOpen
import PhaseTwo.ManuscriptEmbeddingModelHeight

/-!
# The open orbit from transition functions on the closed points
-/
namespace PhaseTwo.ManuscriptEmbedding.Atlas
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace CharTwo.Bar.FiniteGroup
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {X : G.AlgebraAction R}
    {T L : Subalgebra K E} {Z P : Ideal T} {I : Ideal L}

def UnitGerm (P : Ideal T) (x : E) : Prop :=
  ∃ b a : T, b ∉ P ∧ x * (b : E) = a ∧ a ∉ P

theorem unit_germ (hs : Stalk P L I) {x : E} (hu : UnitGerm P x) : x ∉ idealSet I := by
  obtain ⟨b,a,hb,he,ha⟩ := hu
  exact fun h => ha ((hs.satisfies (a := a) hb he).choose_spec.mp h.choose_spec)

variable [Algebra R E] [IsFractionRing R E]

/-- Regular change of coordinates to the orbit cover in both directions. -/
def Overlap (R : Type) [CommRing R] [Algebra R E] (P : Ideal T) : Prop :=
  (∀ r : R, Germ P (algebraMap R E r)) ∧ ∀ t : T, ∃ b a : R,
    UnitGerm P (algebraMap R E b) ∧ (t : E)*algebraMap R E b = algebraMap R E a

omit [Algebra K R] [IsFractionRing R E] in
theorem Overlap.mono {M : Ideal T} (h : Overlap R M) (le : P ≤ M) : Overlap R P := by
  constructor
  · intro r
    obtain ⟨b,a,hb,he⟩ := h.1 r
    exact ⟨_,_,mt (@le b) hb,he⟩
  intro t
  obtain ⟨s,r,⟨b,a,hb,he,ha⟩,hr⟩ := h.2 t
  exact ⟨s,r,⟨_,_,mt (@le b) hb,he,mt (@le a) ha⟩,hr⟩

omit [Algebra K R] in
theorem Overlap.common (h : Overlap R P) (hs : Stalk P L I) :
    ∃ Q : Ideal R, CommonPoint Q P := by
  let i := (algebraMap R E).codRestrict L fun r => (germ_iff hs).mp (h.1 r)
  let Q := I.comap i
  have hi : I.IsPrime := by
    obtain ⟨_,_,_,_,_,rfl⟩ := hs
    infer_instance
  let hq : Q.IsPrime := hi.comap i
  let := i.toAlgebra
  let : IsScalarTower R L E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have loc : IsLocalization.AtPrime L Q := by
    apply (isLocalization_iff Q.primeCompl L).mpr
    refine ⟨fun b => hs.unit _ b.property,fun z => ?_,fun {a b} he => ?_⟩
    · obtain ⟨b,a,hb,he⟩ := hs.present z.property
      obtain ⟨v,u,hv,hu⟩ := h.2 a
      obtain ⟨w,y,hw,hy⟩ := h.2 b
      have hv' : v ∉ Q := fun h' => unit_germ hs hv ⟨(i v).property,h'⟩
      have hw' : i w ∉ I := fun h' => unit_germ hs hw ⟨(i w).property,h'⟩
      have hy' : y ∉ Q := by
        have eq : i y = (⟨_,(hs.base b).choose⟩ : L) * i w := Subtype.ext hy.symm
        show i y ∉ I
        rw [eq]
        exact hi.mul_notMem (mt (hs.base b).choose_spec.mp hb) hw'
      refine ⟨⟨u*w,y*v,hq.mul_notMem hy' hv'⟩,Subtype.ext ?_⟩
      change (z : E)*algebraMap R E (y*v) = algebraMap R E (u*w)
      rw [map_mul,map_mul,←hy,←hu]
      change (z : E)*(b : E) = (a : E) at he
      rw [←he]
      ring
    have e : a = b := IsFractionRing.injective R E (congrArg Subtype.val he)
    exact ⟨1,by rw [e]⟩
  refine ⟨Q,L,I,hs,hq,i.toAlgebra,inferInstance,loc,?_⟩
  obtain ⟨_,_,_,_,hl,he⟩ := hs
  exact ⟨hl,he⟩

end
end PhaseTwo.ManuscriptEmbedding.Atlas
