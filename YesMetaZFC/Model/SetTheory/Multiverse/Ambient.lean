import YesMetaZFC.Model.SetTheory.Multiverse.Observation
import YesMetaZFC.Model.SmallGraph.ZFC
import YesMetaZFC.SetTheory.ProductConstruction

/-! # 小图背景中的集合呈现

在实际笛卡尔积中分离任意外部关系，从而收集模型间的函数图。
任意可数结构也可把载体呈现为背景自然数的子集。
-/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project Internal Model.SmallGraph
universe u v

noncomputable def gh_sg_m {w : SG_set.{u}} (hw : sg_structure.IsOmega w) : Mv_bg_m.{u+1} :=
  ⟨sg_structure, ZFC.models_zf_l sg_project_zfc, w, hw⟩

section
variable {w : SG_set.{u}} (hw : sg_structure.IsOmega w)
local_alias "B" => gh_sg_m hw

theorem gh_sg_rel_l (X Y : (B).model.Domain) (p : (B).model.Domain → (B).model.Domain → Prop) :
    ∃ R, (B).model.IsSetRelation (B).pair_l R ∧ ∀ x y,
      (B).model.PairMember (B).pair_l x y R ↔ (B).model.mem x X ∧ (B).model.mem y Y ∧ p x y := by
  obtain_dep ⟨D, d⟩ := ZF.exists_cartesianProduct (B).zf (B).pair_l X Y
  obtain_dep ⟨R, h⟩ := SG_set.separation D (fun a => ∃ x y, (B).pair_l.Codes a x y ∧ p x y)
  refine ⟨R, fun a ha => ((h a).mp ha).2.elim fun x hx => hx.elim fun y hy => ⟨x,y,hy.1⟩, ?_⟩
  intro x y
  constructor
  · rintro ⟨a, ha, ar⟩
    obtain_dep ⟨ad, s, t, eq, st⟩ := (h a).mp ar
    obtain_dep ⟨u, ux, v, vy, uv⟩ := (d a).mp ad
    obtain ⟨rfl,rfl⟩ := (B).pair_l.injective uv ha
    obtain ⟨rfl,rfl⟩ := (B).pair_l.injective eq ha
    exact ⟨ux,vy,st⟩
  · rintro ⟨hx,hy,hp⟩
    obtain_dep ⟨a,ab⟩ := (B).pair_l.total x y
    exact ⟨a,ab,(h a).mpr ⟨(d a).mpr ⟨x,hx,y,hy,ab⟩,x,y,ab,hp⟩⟩

theorem gh_sg_fun_l {X Y : (B).model.Domain}
    (e : {x // (B).model.mem x X} → {y // (B).model.mem y Y}) :
    ∃ f, (B).model.IsSetFunctionFromTo (B).pair_l f X Y ∧ ∀ x y,
      (B).model.PairMember (B).pair_l x y f ↔ ∃ a : {x // (B).model.mem x X}, a.val = x ∧ (e a).val = y := by
  obtain_dep ⟨f, rel, hf⟩ := gh_sg_rel_l hw X Y (fun x y =>
    ∃ a : {x // (B).model.mem x X}, a.val = x ∧ (e a).val = y)
  have E x y : (B).model.PairMember (B).pair_l x y f ↔ ∃ a, a.val = x ∧ (e a).val = y := by
    refine (hf x y).trans ⟨And.right ∘ And.right, ?_⟩
    rintro ⟨a,rfl,rfl⟩
    exact ⟨a.property,(e a).property,a,rfl,rfl⟩
  have edge (a : {x // (B).model.mem x X}) := (E a.val (e a).val).mpr ⟨a,rfl,rfl⟩
  refine ⟨f, ⟨⟨rel,?_⟩,fun x => ?_,fun x hx => ⟨(e ⟨x,hx⟩).val,(e ⟨x,hx⟩).property,edge ⟨x,hx⟩⟩⟩, E⟩
  · intro x y z hy hz
    obtain ⟨a,ha,rfl⟩ := (E x y).mp hy
    obtain ⟨b,hb,rfl⟩ := (E x z).mp hz
    exact congrArg (fun t => (e t).val) (Subtype.ext (ha.trans hb.symm))
  · exact ⟨fun hx => ⟨_,edge ⟨x,hx⟩⟩,fun ⟨y,hy⟩ => ((hf x y).mp hy).1⟩

theorem gh_sg_inj_l {X Y : (B).model.Domain}
    (e : {x // (B).model.mem x X} → {y // (B).model.mem y Y})
    (inj : Function.Injective e) :
    ∃ f, (B).model.IsSetInjectionFromTo (B).pair_l f X Y ∧ ∀ x y,
      (B).model.PairMember (B).pair_l x y f ↔ ∃ a : {x // (B).model.mem x X}, a.val = x ∧ (e a).val = y := by
  obtain_dep ⟨f, ff, E⟩ := gh_sg_fun_l hw e
  refine ⟨f,⟨ff,?_⟩,E⟩
  intro x y z hx hy
  obtain ⟨a,rfl,ha⟩ := (E x z).mp hx
  obtain ⟨b,rfl,hb⟩ := (E y z).mp hy
  exact congrArg Subtype.val (inj (Subtype.ext (ha.trans hb.symm)))

theorem gh_sg_bij_l {X Y : (B).model.Domain}
    (e : {x // (B).model.mem x X} → {y // (B).model.mem y Y})
    (inj : Function.Injective e) (onto : Function.Surjective e) :
    ∃ f, (B).model.IsSetBijectionFromTo (B).pair_l f X Y ∧ ∀ x y,
      (B).model.PairMember (B).pair_l x y f ↔ ∃ a : {x // (B).model.mem x X}, a.val = x ∧ (e a).val = y := by
  obtain_dep ⟨f,ff,E⟩ := gh_sg_inj_l hw e inj
  refine ⟨f,⟨ff,?_⟩,E⟩
  intro y hy
  obtain_dep ⟨a,ha⟩ := onto ⟨y,hy⟩
  exact ⟨a.val,a.property,(E a.val y).mpr ⟨a,rfl,congrArg Subtype.val ha⟩⟩

theorem gh_sg_encode_l (M : SetTheory.Structure.{v})
    (count : ∃ f : Nat → M.Domain, Function.Surjective f) :
    ∃ N : (B).world_m, ∃ e : M.Domain → N.native_l.Domain,
      Function.Injective e ∧ Function.Surjective e ∧
      (∀ x y, M.mem x y ↔ N.native_l.mem (e x) (e y)) ∧ (B).model.MemberSubset N.carrier w := by
  obtain_dep ⟨f, hf⟩ := count
  obtain_dep ⟨n, hn⟩ := Classical.axiomOfChoice hf
  let K := ZF.modelsKP (B).zf
  obtain_dep ⟨t, ht⟩ := Classical.axiomOfChoice (num_exists_l K)
  let e (x : M.Domain) := t (n x)
  have ei : Function.Injective e := by
    intro a b eq
    have h : Num_d (n b) (e a) := eq.symm ▸ ht (n b)
    exact (hn a).symm.trans ((congrArg f (num_injective_l K (ht (n a)) h)).trans (hn b))
  obtain_dep ⟨X, hX⟩ := SG_set.separation w (fun a => ∃ x, e x = a)
  have read a : (B).model.mem a X ↔ ∃ x, e x = a :=
    (hX a).trans ⟨And.right,fun ⟨x,hx⟩ => ⟨hx ▸ num_mem_l (B).zf.1 hw (ht (n x)),x,hx⟩⟩
  obtain_dep ⟨R, rel, hr⟩ := gh_sg_rel_l hw X X
    (fun a b => ∃ x y, e x = a ∧ e y = b ∧ M.mem x y)
  obtain_dep ⟨c, hc⟩ := (B).pair_l.total X R
  obtain ⟨x⟩ := M.nonempty
  let N : (B).world_m := ⟨c,X,R,hc,⟨e x,(read _).mpr ⟨x,rfl⟩⟩,rel,fun a b h =>
    ⟨((hr a b).mp h).1,((hr a b).mp h).2.1⟩⟩
  let j (x : M.Domain) : N.native_l.Domain := ⟨e x,(read _).mpr ⟨x,rfl⟩⟩
  refine_pack ⟨N,j,fun _ _ h => ei (congrArg Subtype.val h),fun a => ?_,fun x y => ?_,
    fun a ha => ((hX a).mp ha).1⟩
  · obtain_dep ⟨x,h⟩ := (read a.val).mp a.property
    exact ⟨x,Subtype.ext h⟩
  · exact ⟨fun h => (hr (e x) (e y)).mpr ⟨(j x).property,(j y).property,x,y,rfl,rfl,h⟩,
      fun h => (((hr (e x) (e y)).mp h).2.2).elim fun a ha =>
        ha.elim fun b ⟨hx,hy,aMb⟩ => (ei hx) ▸ (ei hy) ▸ aMb⟩

end
end YesMetaZFC.SetTheory.Multiverse
