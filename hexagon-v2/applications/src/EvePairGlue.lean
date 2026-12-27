import EvePairFlat

/-!
# From local lifts of sections to descent of a morphism

For a surjective cover with injective stalk maps, sections lifting the
given pullbacks agree wherever both are defined. Their germs land in the
image of the relevant stalk homomorphism. Factoring there produces local
algebra homomorphisms, and the glued sections witness regularity.
-/
namespace EvePair
open TopologicalSpace Char2Atlas TargetBridge TargetBridge.LRS
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K Y Z D : Type} [Field K] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace D] {P : LRS K Y} {L : LRS K Z} {T : LRS K D}

/-- Factor the local homomorphism by checking representatives of germs.
The equality of target points is used before choosing any representatives. -/
private theorem factor_germs {A B : Type} [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {y z : Y} (e : y = z)
    (d : P.stalk z →ₐ[K] B) (hd : IsLocalHom d)
    (u : A →ₐ[K] B) (hu : Function.Injective u)
    (v : ∀ V : Opens Y, P.obj V → y ∈ V → A)
    (hv : ∀ (V : Opens Y) (s : P.obj V) (m : y ∈ V) (n : z ∈ V),
      u (v V s m) = d (P.germ n s)) :
    ∃ a : P.stalk y →ₐ[K] A, IsLocalHom a ∧
      ∀ (V : Opens Y) (s : P.obj V) (m : y ∈ V), a (P.germ m s) = v V s m := by
  subst z
  have hr (t : P.stalk y) : d t ∈ u.range := by
    obtain ⟨V,m,s,rfl⟩ := P.rep y t
    exact ⟨v V s m,hv V s m m⟩
  let c := AlgEquiv.ofInjective u hu
  let a := c.symm.toAlgHom.comp (d.codRestrict u.range hr)
  have ha (t : P.stalk y) : u (a t) = d t :=
    congrArg Subtype.val (c.apply_symm_apply (d.codRestrict u.range hr t))
  refine ⟨a,⟨fun t h => hd.map_nonunit t ?_⟩,fun V s m => hu ((ha _).trans (hv V s m m).symm)⟩
  rw [←ha]
  exact h.map u

variable {q : Hom T L} {f : Hom T P} {l : Z → Y}
    (hs : Function.Surjective q.pt) (hi : ∀ x, Function.Injective (q.map x))
    (hl : Continuous l) (e : ∀ x, l (q.pt x) = f.pt x)

include hs hi e in
theorem glue_lifts (V : Opens Y) (s : P.obj V)
    (h : ∀ z : preimage hl V, ∃ W : Opens Z, z.val ∈ W ∧ W ≤ preimage hl V ∧
      ∃ t : L.obj W, ∀ x (m : q.pt x ∈ W) (n : f.pt x ∈ V),
        q.map x (L.germ m t) = f.map x (P.germ n s)) :
    ∃ t : L.obj (preimage hl V), ∀ x (m : q.pt x ∈ preimage hl V) (n : f.pt x ∈ V),
      q.map x (L.germ m t) = f.map x (P.germ n s) := by
  choose W m i t ht using h
  have agree (z y : preimage hl V) :
      L.res (inf_le_left : W z ⊓ W y ≤ W z) (t z) = L.res inf_le_right (t y) := by
    apply L.ext
    intro a ha
    obtain ⟨x,rfl⟩ := hs a
    have n : f.pt x ∈ V := (e x) ▸ (show l (q.pt x) ∈ V from i z ha.1)
    apply hi x
    rw [L.germ_res,L.germ_res,ht z x _ n,ht y x _ n]
  obtain ⟨u,hu,_⟩ := L.glue W i (fun z => ⟨z,m z⟩) t agree
  refine ⟨u,fun x hx n => ?_⟩
  let z : preimage hl V := ⟨q.pt x,hx⟩
  have he := L.germ_res (i z) (m z) u
  rw [hu] at he
  exact (congrArg (q.map x) he.symm).trans (ht z x (m z) n)

include hs hi e in
theorem descend_from_sections
    (h : ∀ (V : Opens Y) (s : P.obj V), ∃ t : L.obj (preimage hl V),
      ∀ x (m : q.pt x ∈ preimage hl V) (n : f.pt x ∈ V),
        q.map x (L.germ m t) = f.map x (P.germ n s)) :
    ∃! i : Hom L P, i.comp q = f := by
  choose t ht using h
  have lift (z : Z) :
      ∃ a : P.stalk (l z) →ₐ[K] L.stalk z, IsLocalHom a ∧
        ∀ (V : Opens Y) (s : P.obj V) (m : l z ∈ V),
          a (P.germ m s) = L.germ (U := preimage hl V) (y := z) m (t V s) := by
    obtain ⟨x,rfl⟩ := hs z
    exact factor_germs (P := P) (e x) (f.map x) (f.loc x) (q.map x) (hi x)
      (fun V s m => L.germ (U := preimage hl V) (y := q.pt x) m (t V s))
      (fun V s m n => ht V s x m n)
  choose a ha he using lift
  let i : Hom L P := {
    pt := l
    cont := hl
    map := a
    loc := ha
    regular := fun V s => ⟨t V s,fun z m => (he z V s m).symm⟩ }
  have hiq : i.comp q = f := by
    apply Hom.ext (funext e)
    intro x V m n s
    exact (congrArg (q.map x) (he (q.pt x) V s m)).trans (ht V s x m n)
  exact ⟨i,hiq,fun _ h' => cancel_stalk_cover q hs hi P (h'.trans hiq.symm)⟩

#print axioms glue_lifts
#print axioms descend_from_sections

end
end EvePair
