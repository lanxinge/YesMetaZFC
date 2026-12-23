import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMissingRowCode
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStageInitial

/-! # 由真理论初段反射一行
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y e j P P' x y a V n t h u u' T W G W' a' x' G' : M.Domain}
variable {C' K C : M.Domain}

variable (e : Extensional M) in
/-- P 的 a 截面在 W 中，并且它的每一个条目都早于 t。 -/
set_predicate Rmf_head_d / rmf_head_m (ω a P W C t) in M using e :=
  ⟪∀ y ∈ P, Rth_scope_d(ω,a,y) → y ∈ W ∧ rd_entry0_sat_l(y,t,C)⟫

theoremₛ rmf_head_delta_l {n} (ω a P W C t : Term n) :
    (rmf_head_m ω a P W C t).IsDelta0 :=
  .forallMem _ (.imp (rth_scope_delta_l ..) (.conj (.mem ..) (rd_entry0_delta_l ..)))

variable (e : Extensional M) in
set_predicate Rmf_below_d / rmf_below_m (ω a G W C x) in M using e :=
  ⟪∃ P ∈ G, x ∈ P ∧ ∃ t ∈ W, Rmf_head_d(ω,a,P,W,C,t)⟫

theoremₛ rmf_below_delta_l {n} (ω a G W C x : Term n) :
    (rmf_below_m ω a G W C x).IsDelta0 :=
  .existsMem _ (.conj (.mem ..) (.existsMem _ (rmf_head_delta_l ..)))

variable (e : Extensional M) in
set_predicate Rmf_inside_d / rmf_inside_m (ω a G W x) in M using e :=
  ⟪∃ P ∈ G, x ∈ P ∧ Rmf_le_d(ω,a,P,W)⟫

theoremₛ rmf_inside_delta_l {n} (ω a G W x : Term n) :
    (rmf_inside_m ω a G W x).IsDelta0 :=
  .existsMem _ (.conj (.mem ..) (rmf_le_delta_l ..))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (tr : M.TransitiveSet X) (map : Ra_delta_map_d k X Y j)
    (num : Rd_entry_d ω ω j) (aa : Rd_entry_d a a' j) (gg : Rd_entry_d G G' j)
    (tg : M.mem T G') (slice : ∀ y, M.mem y V ↔ M.mem y T ∧ Rth_scope_d ω a' y)
    (image : Rst_image_d j W V)
include Z tr map num aa gg tg slice image

/-- 只反射一行。若 V 填满像表，取一行落在表内；若有多余条目，
把严格上界一起反射。上界的像一定在 V 内，故反射回来的整行不会越过 V。 -/
theoremₛ Rst_image_d.read_l (x : M.Domain) :
    M.mem x W ↔ Rth_scope_d ω a x ∧ ∃ P, M.mem P G ∧ M.mem x P ∧
      ∃ P', Rd_entry_d P P' j ∧ Rmf_le_d ω a' P' T := by
  haveₛ⟨point,C,C',W',cc,ww,strict,front⟩ := image
  have wx := map.inject.1.input_mem_of_pairMember ww
  have gx := map.inject.1.input_mem_of_pairMember gg
  constructor
  · intro xw
    haveₛ⟨x',_,xx⟩ := map.inject.1.2.2 _ (tr _ wx _ xw)
    haveₛ⟨xt,sc⟩ := (slice _).mp (point _ _ xx xw)
    have scope : Rth_scope_d ω a x := by
      transferₛ from sc via map.delta using [num,aa,xx,rth_scope_delta_l] reading rth_scope_sat_l
    refine ⟨scope,?_⟩
    by_cases full : M.MemberSubset W' V
    · have yes : Rmf_inside_d ω a' G' W' x' :=
        ⟨T,tg,xt,fun y yt h => front.1 _ ((slice _).mpr ⟨yt,h⟩)⟩
      have old : Rmf_inside_d ω a G W x := by
        transferₛ from yes via map.delta using [num,aa,gg,ww,xx,rmf_inside_delta_l] reading rmf_inside_sat_l
      haveₛ⟨P,pg,xp,sub⟩ := old
      haveₛ⟨P',_,pp⟩ := map.inject.1.2.2 _ (tr _ gx _ pg)
      have low : Rmf_le_d ω a' P' W' := by
        transferₛ from sub via map.delta using [num,aa,pp,ww,rmf_le_delta_l] reading rmf_le_sat_l
      exact ⟨P,pg,xp,P',pp,fun y yp h => ((slice _).mp (full _ (low _ yp h))).1⟩
    obtain ⟨t,miss⟩ := Classical.not_forall.mp full
    haveₛ⟨tw,out⟩ := Classical.not_imp.mp miss
    have yes : Rmf_below_d ω a' G' W' C' x' := by
      refine ⟨T,tg,xt,t,tw,fun y yt h => ?_⟩
      have yv := (slice _).mpr ⟨yt,h⟩
      exact ⟨front.1 _ yv,front.2 y yv t tw out⟩
    have old : Rmf_below_d ω a G W C x := by
      transferₛ from yes via map.delta using [num,aa,gg,ww,cc,xx,rmf_below_delta_l] reading rmf_below_sat_l
    haveₛ⟨P,pg,xp,u,uw,early⟩ := old
    haveₛ⟨P',_,pp⟩ := map.inject.1.2.2 _ (tr _ gx _ pg)
    haveₛ⟨u',_,uu⟩ := map.inject.1.2.2 _ (tr _ wx _ uw)
    have low : Rmf_head_d ω a' P' W' C' u' := by
      transferₛ from early via map.delta using [num,aa,pp,ww,cc,uu,rmf_head_delta_l] reading rmf_head_sat_l
    have asymm : Rst_asymm_d W' C' := by
      transferₛ from strict via map.delta using [ww,cc,rst_asymm_delta_l] reading rst_asymm_sat_l
    refine ⟨P,pg,xp,P',pp,fun y yp h => ?_⟩
    haveₛ⟨yw,yu⟩ := low _ yp h
    have uv := point _ _ uu uw
    exact ((slice y).mp (Classical.byContradiction fun no =>
      asymm _ yw _ (front.1 _ uv) yu (front.2 _ uv _ yw no))).1
  rintro ⟨scope,P,pg,xp,P',pp,ok⟩
  haveₛ⟨x',_,xx⟩ := map.inject.1.2.2 _ (tr _ (tr _ gx _ pg) _ xp)
  have xp' : M.mem x' P' := by transferₛ from xp via map.delta using [xx,pp] reading Formula.satisfies_mem_iff
  have sc : Rth_scope_d ω a' x' := by
    transferₛ from scope via map.delta using [num,aa,xx,rth_scope_delta_l] reading rth_scope_sat_l
  have xw := front.1 _ ((slice _).mpr ⟨ok _ xp' sc,sc⟩)
  transferₛ from xw via map.delta using [xx,ww] reading Formula.satisfies_mem_iff

end YesMetaZFC.SetTheory.InnerModel
