import QuotAtlasImmersion

/-! A topological open embedding with invertible maps of stalks
induces isomorphisms on interior sections. The gluing argument also
works for empty opens and reducible spaces. -/
namespace QuotAtlas
open TopologicalSpace Char2Atlas
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K E Q Y Z : Type} [Field K] [Field E] [Algebra K E] [Field Q] [Algebra K Q]
    [TopologicalSpace Y] [TopologicalSpace Z] {L : Y → Subalgebra K E}
    {M : Z → Subalgebra K Q} {V : Opens Y} {F : RingedMap L M}

def StalkIso (F : RingedMap L M) : Prop :=
  ∀ z : Z, ∃ e : L (F.pt z) ≃ₐ[K] M z,
    ∀ (W : Opens Y) (h : F.pt z ∈ W) (s : Sec L W),
      e (germ L ⟨F.pt z,h⟩ s) = germ M ⟨z,h⟩ (F.app W s)

theorem interior_injective (hs : StalkIso F) (hv : (V : Set Y) ⊆ Set.range F.pt) :
    Function.Injective (F.app V) := by
  intro a b h
  apply sec_ext
  rintro ⟨y,hy⟩
  obtain ⟨z,rfl⟩ := hv hy
  obtain ⟨e,he⟩ := hs z
  have eq : germ L ⟨F.pt z,hy⟩ a = germ L ⟨F.pt z,hy⟩ b := by
    apply e.injective
    rw [he,he,h]
  exact congrArg Subtype.val eq

theorem interior_local (rep : Representatives L) (hf : Topology.IsOpenEmbedding F.pt)
    (hs : StalkIso F) (hv : (V : Set Y) ⊆ Set.range F.pt) (t : Sec M (preimage F.cont V))
    (p : V) :
    ∃ (B : Opens Y) (_ : p.val ∈ B) (i : B ≤ V) (s : Sec L B),
      F.app B s = restrict (preimage_le F.cont i) t := by
  obtain ⟨y,hy⟩ := p
  obtain ⟨z,rfl⟩ := hv hy
  obtain ⟨e,he⟩ := hs z
  obtain ⟨U,hu,s,eq⟩ := rep (F.pt z) (e.symm (germ M ⟨z,hy⟩ t))
  have hg : germ M ⟨z,hu⟩ (F.app U s) = germ M ⟨z,hy⟩ t := by
    rw [←he,eq,e.apply_symm_apply]
  obtain ⟨N,hn,i,j,h⟩ := (germ_eq_iff (F.app U s) t (y := z) hu hy).mp
    (congrArg Subtype.val hg)
  let B : Opens Y := ⟨F.pt '' (N : Set Z),hf.isOpenMap _ N.isOpen⟩
  have hi : B ≤ U := by rintro _ ⟨x,hx,rfl⟩; exact i hx
  have hj : B ≤ V := by rintro _ ⟨x,hx,rfl⟩; exact j hx
  have k : preimage F.cont B ≤ N := by
    rintro x ⟨w,hw,eq⟩
    exact hf.injective eq ▸ hw
  refine ⟨B,⟨z,hn,rfl⟩,hj,restrict hi s,?_⟩
  rw [←F.natural]
  exact congrArg (restrict k) h

theorem interior_bijective (rep : Representatives L) (hf : Topology.IsOpenEmbedding F.pt)
    (hs : StalkIso F) (hv : (V : Set Y) ⊆ Set.range F.pt) :
    Function.Bijective (F.app V) := by
  refine ⟨interior_injective hs hv,fun t => ?_⟩
  choose W mem i s eq using interior_local rep hf hs hv t
  have agree (x y : V) : restrict (inf_le_left : W x ⊓ W y ≤ W x) (s x) =
      restrict inf_le_right (s y) := by
    apply interior_injective hs (V := W x ⊓ W y) (fun _ h => hv (i x h.1))
    rw [←F.natural,←F.natural,eq,eq]
    rfl
  obtain ⟨a,ha,_⟩ := sheaf W i (fun x => ⟨x,mem x⟩) s agree
  refine ⟨a,sec_ext fun z => ?_⟩
  let x : V := ⟨F.pt z.val,z.property⟩
  have h := F.natural (i x) a
  rw [ha,eq] at h
  exact congrArg (fun u : Sec M (preimage F.cont (W x)) => u.val ⟨z.val,mem x⟩) h

#print axioms interior_injective
#print axioms interior_local
#print axioms interior_bijective

end
end QuotAtlas
