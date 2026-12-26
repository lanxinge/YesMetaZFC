import YesMetaZFC.Model.Forcing.Ground.TreeShift
import YesMetaZFC.SetTheory.Descriptive.UniversallyBaire
import YesMetaZFC.Tactic.Transfer
open scoped YesMetaZFC.Tactic.Slim

/-! # 对成员的所有子集封闭时，拓扑泛 Baire 性向下绝对

任意并所用的开集族、第一纲覆盖的值域和序列图均由旧集合的子集给出。
特别适用于真实累积层的包含映射。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel SetTheory.Descriptive SetTheory.Topology
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (hM : M.Models ZF) (hN : N.Models ZF)
  (e : M.Domain → N.Domain) (inj : Function.Injective e)
  (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
  (sub : ∀ a y, N.MemberSubset y (e a) → ∃ b, e b = y)
local_alias "I" => kp_pair_l (ZF.modelsKP hM)
local_alias "J" => kp_pair_l (ZF.modelsKP hN)
include inj full

include sub in
theoremₛ image_top_l {X τ} (top : Top_d X τ) : Top_d (e X) (e τ) := by
  have mem a b := image_member_l e inj full (a := a) (b := b)
  obtain ⟨inside,whole,⟨o,empty,ho⟩,inter,union⟩ := top
  refine ⟨?_,(mem X τ).mpr whole,⟨e o,?_,(mem o τ).mpr ho⟩,?_,?_⟩
  · intro U hu
    obtain ⟨u,h,rfl⟩ := (full τ U).mp hu
    exact (image_subset_iff_l e inj full).mpr (inside u h)
  · intro z hz
    obtain ⟨a,ha,_⟩ := (full o z).mp hz
    exact empty a ha
  · intro U V hu hv
    obtain ⟨u,a,rfl⟩ := (full τ U).mp hu
    obtain ⟨v,b,rfl⟩ := (full τ V).mp hv
    obtain ⟨w,hw,h⟩ := inter u v a b
    refine ⟨e w,fun z => ⟨?_,?_⟩,(mem w τ).mpr h⟩
    · intro hz
      obtain ⟨x,hx,rfl⟩ := (full w z).mp hz
      exact ⟨(mem x u).mpr ((hw x).mp hx).1,(mem x v).mpr ((hw x).mp hx).2⟩
    · rintro ⟨zu,zv⟩
      obtain ⟨x,hx,rfl⟩ := (full u z).mp zu
      exact (mem x w).mpr ((hw x).mpr ⟨hx,(mem x v).mp zv⟩)
  · intro G hg
    obtain ⟨g,rfl⟩ := sub τ G hg
    obtain ⟨u,hu,h⟩ := union g ((image_subset_iff_l e inj full).mp hg)
    refine ⟨e u,fun z => ⟨?_,?_⟩,(mem u τ).mpr h⟩
    · intro hz
      obtain ⟨x,hx,rfl⟩ := (full u z).mp hz
      obtain ⟨v,hv,xv⟩ := (hu x).mp hx
      exact ⟨e v,(mem v g).mpr hv,(mem x v).mpr xv⟩
    · rintro ⟨V,hv,zv⟩
      obtain ⟨v,h,rfl⟩ := (full g V).mp hv
      obtain ⟨x,hx,rfl⟩ := (full v z).mp zv
      exact (mem x u).mpr ((hu x).mpr ⟨v,h,hx⟩)

private theoremₛ image_pre_l {X Y f U V} (fn : M.IsSetFunctionFromTo I f X Y)
    (pre : ∀ x, M.mem x U ↔ ∃ y, M.mem y V ∧ Rd_entry_d x y f) :
    ∀ x, N.mem x (e U) ↔ ∃ y, N.mem y (e V) ∧ Rd_entry_d x y (e f) := by
  intro z
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := (full U z).mp hz
    obtain ⟨y,hy,p,pair,hp⟩ := (pre x).mp hx
    exact ⟨e y,(image_member_l e inj full).mpr hy,e p,image_kpair_l e full pair,(image_member_l e inj full).mpr hp⟩
  · rintro ⟨y,hy,zy⟩
    obtain ⟨x,v,xv,rfl,rfl⟩ := (image_entries_l e full fn.1.1 z y).mp zy
    exact (image_member_l e inj full).mpr ((pre x).mpr ⟨v,(image_member_l e inj full).mp hy,xv⟩)

theoremₛ image_cont_l {X Y τ σ f} (cont : Tp_cont_d I X Y τ σ f) :
    Tp_cont_d J (e X) (e Y) (e τ) (e σ) (e f) := by
  refine ⟨image_function_l e inj full cont.1,?_⟩
  intro V hV
  obtain ⟨v,hv,rfl⟩ := (full σ V).mp hV
  obtain ⟨u,hu,pre⟩ := cont.2 v hv
  exact ⟨e u,(image_member_l e inj full).mpr hu,image_pre_l hM e inj full cont.1 pre⟩

include hM hN sub

theoremₛ image_fn_pull_l {D Y f} (fn : Fn0_d (e D) (e Y) f) :
    ∃ g, Fn0_d D Y g ∧ e g = f := by
  letₛ P := ⟪D × Y⟫ using I
  have prod : N.IsCartesianProduct J (e P) (e D) (e Y) := image_product_l e inj full hP
  obtain ⟨g,rfl⟩ := sub P f (fun p hp => (prod p).mpr (fn.1 p hp))
  refine ⟨g,?_,rfl⟩
  transferₛ from fn via [delta0_image_l e inj full] using [hM.1,hN.1] reading fn0_sat_l

theoremₛ image_baire_full_l {ω B} (base : Baire_d I ω B) : Baire_d J (e ω) (e B) := by
  refine ⟨image_omega_kp_l e inj full hM (ZF.modelsKP hN) base.1,fun y => ⟨?_,?_⟩⟩
  · intro hy
    obtain ⟨x,hx,rfl⟩ := (full B y).mp hy
    exact image_function_l e inj full ((base.2 x).mp hx)
  · intro fy
    obtain ⟨x,fx,rfl⟩ := image_fn_pull_l hM hN e inj full sub (fn0_of_function_l (ZF.modelsKP hN) fy)
    exact (image_member_l e inj full).mpr ((base.2 x).mpr (fn0_function_l (ZF.modelsKP hM) fx))

theoremₛ image_bp_pull_l {ω X τ E} (bp : Tp_bp_d (e ω) (e X) (e τ) (e E)) :
    Tp_bp_d ω X τ E := by
  obtain ⟨inside,O,ho,S,err,ss,D,F,fn,thin,cover⟩ := bp
  obtain ⟨o,h,rfl⟩ := (full τ O).mp ho
  obtain ⟨s,rfl⟩ := sub X S ss
  letₛ W := ⟪𝒫(X)⟫
  have dw : N.MemberSubset D (e W) := by
    intro u hu
    obtain ⟨v,rfl⟩ := sub X u (thin u hu).1
    exact (image_member_l e inj full).mpr ((hW v).mpr ((image_subset_iff_l e inj full).mp (thin _ hu).1))
  obtain ⟨d,rfl⟩ := sub W D dw
  obtain ⟨f,hf,rfl⟩ := image_fn_pull_l hM hN e inj full sub fn
  have mem a b := image_member_l e inj full (a := a) (b := b)
  refine ⟨(image_subset_iff_l e inj full).mp inside,o,h,s,?_,(image_subset_iff_l e inj full).mp ss,d,f,hf,?_,?_⟩
  · intro x hx
    apply (mem x s).mp
    apply err
    simpa only [mem] using hx
  · intro t ht
    have ht' := thin (e t) ((mem t d).mpr ht)
    transferₛ from ht' via [delta0_image_l e inj full] using [tp_nwd_delta_l] reading tp_nwd_sat_l
  · intro x hx
    obtain ⟨i,hi,t,ht,it,xt⟩ := cover (e x) ((mem x s).mpr hx)
    obtain ⟨j,hj,rfl⟩ := (full ω i).mp hi
    obtain ⟨v,hv,rfl⟩ := (full d t).mp ht
    exact ⟨j,hj,v,hv,(image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP hM)) hN.1 j v f).mpr it,
      (mem x v).mp xt⟩

theoremₛ image_ub_pull_l {ω B τ A}
    (base : Baire_d I ω B) (top : Top_d B τ)
    (ub : Ub_top_d hN (e ω) (e B) (e τ) (e A)) : Ub_top_d hM ω B τ A := by
  refine ⟨base,top,(image_subset_iff_l e inj full).mp ub.sub,?_⟩
  intro X σ f E topo cont pre
  have pre' x : M.mem x E ↔ ∃ y, M.mem y A ∧ Rd_entry_d x y f := by
    exact (pre x).trans ⟨And.right,fun ⟨y,hy,xy⟩ => ⟨(cont.1.2.1 x).mpr ⟨y,xy⟩,y,hy,xy⟩⟩
  have moved := image_pre_l hM e inj full cont.1 pre'
  have continuous := image_cont_l hM hN e inj full cont
  exact image_bp_pull_l hM hN e inj full sub (ub.pullback _ _ _ _
    (image_top_l e inj full sub topo) continuous fun z => (moved z).trans
      ⟨fun h => ⟨h.elim fun y hy => (continuous.1.2.1 z).mpr ⟨y,hy.2⟩,h⟩,And.right⟩)

omit hM hN sub inj full in
theoremₛ ds_open_delta_l {n} (S B U : Term n) : (open_m S B U).IsDelta0 :=
  .conj (.atom ..) (.forallMem _ (.existsMem _ (.conj (.atom ..) (.forallMem _ (.imp (.atom ..) (.mem ..))))))

/-- 真实的柱拓扑在秩层中仍为该层自己的柱拓扑。 -/
theoremₛ ub_baire_pull_l {ω B τ A} (hw : M.IsOmega ω)
    (target : Ds_baire_top_d J (e ω) B τ) (ub : Ub_top_d hN (e ω) B τ (e A)) :
    ∃ b t, Ds_baire_top_d I ω b t ∧ Ub_top_d hM ω b t A := by
  obtain ⟨b,space⟩ := baire_exists_l I hM hw
  have space' := image_baire_full_l hM hN e inj full sub space
  have eq := ds_space_unique_l J hN.1 space'.2 ub.baire.2
  subst B
  obtain ⟨S,hS⟩ := ZF.fseq_space_exists_l I hM hw ω
  obtain ⟨t,top,opens⟩ := ds_topology_l I hM hw space.2 hS
  have seq := image_fseq_l hM hN e inj full hw ub.baire.1 hS
  obtain ⟨T,hT,basis⟩ := target
  have same : e S = T := hN.1.eq_of_same_members _ _ (fun s => (seq s).trans (hT s).symm)
  subst T
  have eqt : e t = τ := hN.1.eq_of_same_members _ _ (fun U => by
    rw [basis U]
    constructor
    · intro hu
      obtain ⟨u,h,rfl⟩ := (full t U).mp hu
      have op := (opens u).mp h
      transferₛ from op via [delta0_image_l e inj full] using [ds_open_delta_l] reading open_sat_l
    · intro h
      obtain ⟨u,rfl⟩ := sub b U h.1
      apply (image_member_l e inj full).mpr
      apply (opens u).mpr
      transferₛ from h via [delta0_image_l e inj full] using [ds_open_delta_l] reading open_sat_l)
  subst τ
  exact ⟨b,t,⟨S,hS,opens⟩,image_ub_pull_l hM hN e inj full sub space top ub⟩

end YesMetaZFC.Model.Forcing.Internal
