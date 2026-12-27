import TargetBridgeHom

/-! On the image of an open immersion, pullback on the original sheaves is
invertible. No affine or irreducibility assumptions are used here. -/
namespace TargetBridge.LRS.Hom
open TopologicalSpace Char2Atlas
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 560000

variable {K Y Z : Type} [Field K] [TopologicalSpace Y] [TopologicalSpace Z]
    {P : LRS K Y} {S : LRS K Z}

structure IsOpenImmersion (f : Hom S P) : Prop where
  emb : Topology.IsOpenEmbedding f.pt
  iso : ∀ z, Function.Bijective (f.map z)

namespace IsOpenImmersion
variable {f : Hom S P} (hf : IsOpenImmersion f) {V : Opens Y}

def image : Opens Y := ⟨Set.range f.pt,hf.emb.isOpen_range⟩

def param : Z ≃ₜ hf.image := hf.emb.isEmbedding.toHomeomorph

theorem interior_inj (hv : V ≤ hf.image) : Function.Injective (f.pull V) := by
  intro s t e
  apply P.ext
  intro y hy
  obtain ⟨z, rfl⟩ := hv hy
  apply (hf.iso z).1
  exact (f.pull_germ z hy s).symm.trans
    ((congrArg (S.germ (U := preimage f.cont V) (y := z) hy) e).trans (f.pull_germ z hy t))

theorem lift_near (hv : V ≤ hf.image) (t : S.obj (preimage f.cont V)) (p : V) :
    ∃ (B : Opens Y) (_ : p.val ∈ B) (k : B ≤ V) (s : P.obj B),
      f.pull B s = S.res (preimage_le f.cont k) t := by
  obtain ⟨y,hy⟩ := p
  obtain ⟨z,rfl⟩ := hv hy
  obtain ⟨a, ha⟩ := (hf.iso z).2 (S.germ (U := preimage f.cont V) (y := z) hy t)
  obtain ⟨U,hu,s,rfl⟩ := P.rep (f.pt z) a
  obtain ⟨N,m,i,j,e⟩ := S.eq (y := z) (U := preimage f.cont U) (V := preimage f.cont V)
    hu hy (f.pull U s) t ((f.pull_germ z hu s).trans ha)
  let B : Opens Y := ⟨f.pt '' (N : Set Z), hf.emb.isOpenMap _ N.isOpen⟩
  have l : B ≤ U := by rintro _ ⟨x,hx,rfl⟩; exact i hx
  have r : B ≤ V := by rintro _ ⟨x,hx,rfl⟩; exact j hx
  have k : preimage f.cont B ≤ N := by
    rintro x ⟨w,hw,eq⟩
    exact hf.emb.injective eq ▸ hw
  refine ⟨B, ⟨z,m,rfl⟩, r, P.res l s, ?_⟩
  have he := congrArg (S.res k) e
  rw [S.comp, S.comp] at he
  exact (f.natural l s).symm.trans he

theorem interior (hv : V ≤ hf.image) : Function.Bijective (f.pull V) := by
  refine ⟨hf.interior_inj hv, fun t => ?_⟩
  choose W m i s e using hf.lift_near hv t
  have agree (x y : V) : P.res (inf_le_left : W x ⊓ W y ≤ W x) (s x) =
      P.res inf_le_right (s y) := by
    apply hf.interior_inj (inf_le_left.trans ((i x).trans hv))
    rw [← f.natural, ← f.natural, e, e, S.comp, S.comp]
  obtain ⟨a,ha,_⟩ := P.glue W i (fun x => ⟨x,m x⟩) s agree
  refine ⟨a, S.ext fun z hz => ?_⟩
  let x : V := ⟨f.pt z,hz⟩
  have he := f.natural (i x) a
  rw [ha,e] at he
  have hm : z ∈ preimage f.cont (W x) := m x
  have eq := congrArg (S.germ hm) he
  exact (S.germ_res (preimage_le f.cont (i x)) hm (f.pull V a)).symm.trans
    (eq.trans (S.germ_res (preimage_le f.cont (i x)) hm t))

def interiorEquiv (hv : V ≤ hf.image) : P.obj V ≃ₐ[K] S.obj (preimage f.cont V) :=
  AlgEquiv.ofBijective (f.pull V) (hf.interior hv)

#print axioms lift_near
#print axioms interior
#print axioms interiorEquiv

end IsOpenImmersion
end
end TargetBridge.LRS.Hom
