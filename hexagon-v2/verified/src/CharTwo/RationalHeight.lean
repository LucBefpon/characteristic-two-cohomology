import CharTwo.RationalUntwist
import CharTwo.IncreasingMap

/-!
# Transporting the height comparison by an equivariant isomorphism

The largest submodules of bounded weight height are preserved. Their
Rees quotients are identified degree by degree, including the induced
filtration on any prescribed second degree.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false

variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] {G : AffineGroup K A} {X : G.AlgebraAction R}
    {Y : G.AlgebraAction S} {e : R ≃ₐ[K] S}

namespace AffineGroup.RationalIso
variable [Infinite K] {F : G.Flag} (h : RationalIso X Y e) (d : F.Data)

include h in
theorem weight (a : F.P) (x : R) :
    e x ∈ d.weight Y.rep a ↔ x ∈ d.weight X.rep a := by
  rw [d.eig_iff Y.rep,d.eig_iff X.rep]
  apply forall_congr'
  intro t
  rw [Y.act_rep,X.act_rep,h.act,← map_smul,e.injective.eq_iff]

include h in
theorem preservesW : (d.heightFiltration X).Preserves (d.heightFiltration Y) e.toAlgHom := by
  intro m x hx
  exact (d.split X.rep).level_map (d.split Y.rep) e.toLinearMap
    (fun g x => by rw [X.act_rep,Y.act_rep]; exact (h.act g x).symm) hx

include h in
theorem level (m : ℤ) (x : R) :
    e x ∈ d.W Y.rep m ↔ x ∈ d.W X.rep m := by
  refine ⟨fun hx => ?_,h.preservesW d m x⟩
  have hy : e.symm (e x) ∈ d.W X.rep m := h.symm.preservesW d m _ hx
  rwa [AlgEquiv.symm_apply_apply] at hy

def heights : d.GrW X ≃ₐ[K] d.GrW Y :=
  Increasing.grEquiv (h.preservesW d) (h.symm.preservesW d)

theorem heights_leading (m : ℤ) (x : R) (hx : x ∈ d.W X.rep m) :
    h.heights d (d.leading X m x hx) = d.leading Y m (e x) ((h.level d m x).mpr hx) :=
  Increasing.grEquiv_term (h.preservesW d) (h.symm.preservesW d) m ⟨x,hx⟩

theorem heights_component (m : ℤ) (z : d.GrW X) :
    h.heights d ((d.heightFiltration X).component m z) =
      (d.heightFiltration Y).component m (h.heights d z) :=
  (h.preservesW d).grMap_component m z

theorem heights_grade (m : ℤ) (z : d.GrW X) :
    h.heights d z ∈ (d.heightFiltration Y).grade m ↔ z ∈ (d.heightFiltration X).grade m :=
  Increasing.grEquiv_grade (h.preservesW d) (h.symm.preservesW d) m z

theorem heights_piece {P : Submodule K R} {Q : Submodule K S}
    (eq : ∀ x, e x ∈ Q ↔ x ∈ P) (z : d.GrW X) :
    d.inducedPiece Y Q (h.heights d z) ↔ d.inducedPiece X P z := by
  constructor
  · intro hz m
    obtain ⟨y,hy,hq,he⟩ := hz m
    obtain ⟨x,rfl⟩ := e.surjective y
    refine ⟨x,(h.level d m x).mp hy,(eq x).mp hq,(h.heights d).injective ?_⟩
    rw [h.heights_leading,h.heights_component]
    exact he
  intro hz m
  obtain ⟨x,hx,hp,he⟩ := hz m
  exact ⟨e x,(h.level d m x).mpr hx,(eq x).mpr hp,
    (h.heights_leading d m x hx).symm.trans ((congrArg (h.heights d) he).trans
      (h.heights_component d m z))⟩

def heightIso (t : d.HeightIso Y) : d.HeightIso X where
  equiv := (h.heights d).trans t.equiv
  height m z := (t.height m _).trans (h.heights_grade d m z)
  action m x hx g i y := by
    rw [AlgEquiv.trans_apply,AlgEquiv.trans_apply,h.heights_leading,h.heights_leading]
    refine Eq.trans ?_ (t.action m (e x) ((h.level d m x).mpr hx) g i y)
    have h' : d.leading Y m (e (X.act g x)) ((h.level d m _).mpr (d.W_act X hx g)) =
        d.leading Y m (Y.act g (e x)) (d.W_act Y ((h.level d m x).mpr hx) g) :=
      congrArg ((d.heightFiltration Y).term m) (Subtype.ext (h.act g x).symm)
    rw [h']

end AffineGroup.RationalIso
end
end CharTwo
