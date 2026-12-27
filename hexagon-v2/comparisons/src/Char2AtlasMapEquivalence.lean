import Char2AtlasCenterMap

/-! Equivalence of local centers and morphisms on sheaves which meet the
common open and agree there on R. Both uniqueness assertions are proved. -/
namespace Char2Atlas
open TopologicalSpace
noncomputable section
set_option autoImplicit false

variable {K E Q H Y Z ι κ R : Type} [Field K] [Field E] [Algebra K E] [Field Q] [Algebra K Q]
    [CommRing H] {j : Q →+* H} {φ : E →+* H} [TopologicalSpace Y] [TopologicalSpace Z]
    {M : Z → Subalgebra K Q} {L : Y → Subalgebra K E} {O : Opens Y}

theorem RingedMap.ext {F G : RingedMap L M} (h : F.pt = G.pt)
    (he : ∀ U (s : Sec L U) (x : Z) (hx : F.pt x ∈ U) (hx' : G.pt x ∈ U),
      (F.app U s).val ⟨x, hx⟩ = (G.app U s).val ⟨x, hx'⟩) : F = G := by
  cases F with
  | mk f hf a _ _ =>
    cases G with
    | mk g hg b _ _ =>
      change f = g at h
      subst g
      have e : a = b := by
        funext U
        exact AlgHom.ext fun s => sec_ext fun x => he U s x.val x.property x.property
      subst b
      rfl

variable [PreirreducibleSpace Y] [PreirreducibleSpace Z]
    [∀ y, IsLocalRing (L y)] [∀ z, IsLocalRing (M z)]
    {T : ι → Subalgebra K E} [∀ i, IsFractionRing (T i) E] {c : ∀ i, Affine L (T i)}
    [CommRing R] [Algebra K R] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    (o : Identification L (Base.rings K R E) O)

theorem RingedMap.unique (hj : Function.Injective j) (sep : ClosedDiagonal c)
    (cover : ∀ y, ∃ i, y ∈ (c i).domain)
    {F G : RingedMap L M} (hF : F.Agrees o j φ) (hG : G.Agrees o j φ) : F = G := by
  have e : F.pt = G.pt := by
    funext x
    exact sep.unique_center cover (j := j.comp (M x).val.toRingHom)
      (fun _ _ e => Subtype.ext (hj e))
      (F.center o (representatives c cover) hF x) (G.center o (representatives c cover) hG x)
  apply RingedMap.ext e
  intro U s x hx hx'
  apply hj
  rw [F.formula o hF, G.formula o hG]
  exact congrArg (fun a : U => φ (s.val a)) (Subtype.ext (congrFun e x))

def CenterAt (L : Y → Subalgebra K E) (M : Z → Subalgebra K Q) (j : Q →+* H)
    (φ : E →+* H) (x : Z) (y : Y) : Prop :=
  Center L (j.comp (M x).val.toRingHom) φ y

theorem map_iff_centers [∀ i, Algebra.FiniteType K (T i)]
    (hj : Function.Injective j) (hs : SameScalars K j φ)
    (sep : ClosedDiagonal c) (cover : ∀ y, ∃ i, y ∈ (c i).domain)
    {A : κ → Subalgebra K Q} {d : ∀ i, Affine M (A i)} (source : ∀ x, ∃ i, x ∈ (d i).domain) :
    (∃! F : RingedMap L M, F.Agrees o j φ) ↔
      (∀ x, ∃ y, CenterAt L M j φ x y) ∧ (∃ x y, y ∈ O ∧ CenterAt L M j φ x y) := by
  constructor
  · rintro ⟨F, hF, _⟩
    have hc := F.center o (representatives c cover) hF
    obtain ⟨x, hx, _⟩ := hF
    exact ⟨fun z => ⟨_, hc z⟩, x, _, hx, hc x⟩
  · rintro ⟨h, x, y, hy, hc⟩
    choose f hf using h
    have he : f x = y := sep.unique_center cover (j := j.comp (M x).val.toRingHom)
      (fun _ _ e => Subtype.ext (hj e)) (hf x) hc
    have cont : Continuous f := hs.continuous hj sep cover source hf
    obtain ⟨F, hF, hval⟩ := ringed_of_centers hj cont (φ := φ) (M := M) (L := L) hf
    have hx : F.pt x ∈ O := by rw [hF, he]; exact hy
    have hag : F.Agrees o j φ := ⟨x, hx, fun r => hval O (baseOn o.regular le_rfl r) x hx⟩
    exact ⟨F, hag, fun _ h' => RingedMap.unique o hj sep cover h' hag⟩

end
end Char2Atlas
