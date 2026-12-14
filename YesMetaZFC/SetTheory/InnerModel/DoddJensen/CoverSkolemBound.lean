import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStagePartEscape
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseRelative

/-! # 在 K 中取规范 Skolem 壳，在背景中控制其大小

只要求种子由一个属于 K、在背景中至多 μ 大的集合覆盖。不要求
这个外部大小估计由 K 中的单射见证。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
private theoremₛ dj_hull_reflect_l {M : Structure.{u}} {N : Structure.{u}}
    (Z : M.Models ZF) (W : N.Models ZF) {e : N.Domain → M.Domain}
    (im : Im_d (M := M) (N := N) e) {o a p : N.Domain} {β Y L H}
    (ho : N.IsOmega o) (hw : M.IsOmega (e o)) (ob : M.IsOrdinal β)
    (ord : Ra_order_value_d (e a) β Y L)
    (h : Ra_sw_hull_d (ZF.modelsKP Z) (e o) (e a) Y L (e p) H) :
    ∃ G, e G = H := by
  let k := ZF.modelsKP Z
  let l := ZF.modelsKP W
  obtain_dep ⟨b,rfl⟩ := im.ord β ob
  have ob' := (KP.kp_ord_image_l l k e im.inj im.full).mpr ob
  obtain_dep ⟨B,R,order⟩ := ra_order_value_exists_l (ZF.models_kpi_l W) a b
  obtain ⟨rfl,rfl⟩ := ra_order_value_unique_l (ZF.models_kpi_l Z) (order.image_l e im.inj im.full) ord
  have sub : N.MemberSubset p B := fun x xp =>
    im.mem_l.mp (h.2.1.1 (e x) (h.1 (e x) (im.mem_l.mpr xp)))
  obtain_dep ⟨G,cl⟩ := ra_sw_hull_order_l W ho ob' order sub
  have out := cl.transitive_image_l W Z e im.inj im.full ho hw ob' order
  exact ⟨G,out.unique_l k h⟩

variable {M : Structure.{u}} {ω μ A b Y H P L β : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.models_kpi_l Z
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
include hw

theoremₛ Dj_core_d.skolem_level_l (ca : Dj_core_d k ω A)
    (ob : M.IsOrdinal b) (lev : Ja_value_d A b Y) : Dj_core_d k ω Y := by
  have im := dj_core_inner_l Z ω
  let a : D.Domain := ⟨A,ca⟩
  let d : D.Domain := ⟨b,dj_core_ordinal_l Z b ob⟩
  obtain_dep ⟨B,hB⟩ := ja_value_exists_l (ZF.models_kpi_l W) a d
  have out := Ja_value_d.image_l (M := D) (N := M) e im.inj im.full hB
  have eq : B.val = Y := ja_value_unique_l K out lev
  exact eq ▸ B.property

theoremₛ Ra_sw_hull_d.in_core_l (ca : Dj_core_d k ω A) (cp : Dj_core_d k ω P)
    (ob : M.IsOrdinal β) (ord : Ra_order_value_d A β Y L)
    (h : Ra_sw_hull_d k ω A Y L P H) : Dj_core_d k ω H := by
  obtain_dep ⟨G,eq⟩ := dj_hull_reflect_l Z W (dj_core_inner_l Z ω) (a := ⟨A,ca⟩)
    (p := ⟨P,cp⟩) (dj_core_omega_l Z hw) hw ob ord h
  exact eq ▸ G.property

theoremₛ dj_skolem_seed_l {V q} (inf : M.IsInfiniteCardinal I ω μ)
    (cy : Dj_core_d k ω Y) (cv : Dj_core_d k ω V)
    (sm : M.CardinalLessOrEqual I V μ) (qy : M.mem q Y) :
    ∃ P, Dj_core_d k ω P ∧ M.MemberSubset P Y ∧ M.CardinalLessOrEqual I P μ ∧
      M.mem q P ∧ ∀ z, M.mem z Y → M.mem z V → M.mem z P := by
  have im := dj_core_inner_l Z ω
  let y : D.Domain := ⟨Y,cy⟩
  let v : D.Domain := ⟨V,cv⟩
  let u : D.Domain := ⟨q,cy.transitive_l Z qy⟩
  obtain_dep ⟨T,cut⟩ := KP.intersection_exists_d l v y
  have sub : M.MemberSubset T.val V := fun z zt =>
    ((cut ⟨z,T.property.transitive_l Z zt⟩).mp zt).1
  obtain_dep ⟨_,i⟩ := ZF.exists_inclusionInjection Z I sub
  obtain_dep ⟨_,j⟩ := sm
  obtainₛ S,ins := ⟪T ∪ {u}⟫ via l
  have add : ∀ z, M.mem z S.val ↔ M.mem z T.val ∨ z = q := im.insert_l ins
  refine ⟨S.val,S.property,?_,ZF.infinite_insert_l I Z hw inf (ZF.exists_compositionInjection Z I i j) add,
    (add q).mpr (.inr rfl),fun z zy zv => (add z).mpr (.inl
      ((cut ⟨z,cy.transitive_l Z zy⟩).mpr ⟨zv,zy⟩))⟩
  intro z zs
  rcases (add z).mp zs with zt | rfl
  · exact ((cut ⟨z,T.property.transitive_l Z zt⟩).mp zt).2
  exact qy

theoremₛ dj_skolem_cover_l {V q} (inf : M.IsInfiniteCardinal I ω μ)
    (ca : Dj_core_d k ω A) (ob : M.IsOrdinal b) (lev : Ja_value_d A b Y)
    (cv : Dj_core_d k ω V) (sm : M.CardinalLessOrEqual I V μ) (qy : M.mem q Y) :
    ∃ β L H, M.IsOrdinal β ∧ Ra_order_value_d A β Y L ∧ Dj_core_d k ω H ∧
      M.CardinalLessOrEqual I H μ ∧ Ra_sw_closed_d k ω A Y L H ∧
      M.mem q H ∧ ∀ z, M.mem z Y → M.mem z V → M.mem z H := by
  obtain_dep ⟨P,cp,py,small,qp,all⟩ := dj_skolem_seed_l C hw inf (ca.skolem_level_l C hw ob lev) cv sm qy
  obtain_dep ⟨β,L,H,ord,order,hull⟩ := ra_sw_hull_exists_l Z ob hw lev py
  obtain_dep ⟨_,_,_,_,fn,_,_,_,_,_,_,closed⟩ := hull.chain_l Z hw ord order
  exact ⟨β,L,H,ord,order,hull.in_core_l C hw ca cp ord order,
    ZFC.fc_hull_bound_l I C hw inf fn inf.2 small closed,hull.2.1,
    hull.1 q qp,fun z zy zv => hull.1 z (all z zy zv)⟩

end YesMetaZFC.SetTheory.InnerModel
