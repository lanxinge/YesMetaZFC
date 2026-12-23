import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAmenablePair

/-! # 从后继层可见的条目还原带标号结构
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {P x a b r δ t h D q p B s T U W W' K : M.Domain}

/-- 将后继层中可见的整段谓词拆回旧部分和顶行，分别用 0 与 1 编码。
这里的 δ 是真实序数高度，允许它不同于宏层号。 -/
structure Ra_split_d (D a U W δ P T B : M.Domain) : Prop where
  trace : Ra_cut_d D W P
  level : Ja_value_d P a U
  step : Ja_step_d P U W
  row : ∀ t, M.mem t T ↔ M.mem t U ∧ Rd_entry_d δ t D
  pair : Ra_pair_pred_d U D T B
  append : Ra_append_d U B δ P
  inside : M.mem B W

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

theoremₛ ja_split_l (oa : M.IsOrdinal a) (lu : Ja_value_d D a U) (step : Ja_step_d D U W)
    (od : M.IsOrdinal δ) (ht : Ra_height_d δ U)
    (tags : ∀ p, M.mem p D → M.mem p W → ¬ M.mem p U → ∃ t, M.mem t U ∧ KPair_d M p δ t) :
    ∃ P T B, Ra_split_d D a U W δ P T B := by
  haveₛ⟨b,ob,succ⟩ := KP.ordinal_successor_l k oa
  haveₛ⟨W',lw⟩ := ja_value_exists_l K D b
  obtain rfl := ja_step_unique_l K step (ja_successor_l K oa succ lu lw)
  have tw := ja_value_trans_l K lw
  haveₛ⟨P,cut⟩ := ra_cut_exists_l k D W
  have same x (xw : M.mem x W) : M.mem x D ↔ M.mem x P :=
    ⟨cut.2 _ xw,fun xp => (cut.1 _ xp).2⟩
  have spec := ja_step_spec_l K step
  have level := ja_value_congr_l K oa lu (B := P) fun x xu => same x (spec.2.1 x xu)
  have next := ja_step_congr_l K step (B := P) fun _ h x hx => same x (tw _ h _ hx)
  haveₛ⟨r,rw,part⟩ := ja_ordinal_part_l Z ob lw spec.2.2
  have dw : M.mem δ W := Z.1.eq_of_same_members r δ (fun t => (part t).trans (ht t).symm) ▸ rw
  obtainₛ T,row := ⟪x ∈ U | rd_entry0_sat_l(δ,x,D)⟫
  haveₛ⟨B,pair⟩ := ra_pair_pred_l Z U D T
  have cl := (ja_value_closed_l K oa lu).1
  have app : Ra_append_d U B δ P := by
    intro p
    constructor
    · intro pp
      obtain ⟨pw,pd⟩ := cut.1 _ pp
      by_cases pu : M.mem p U
      · haveₛ⟨x,xu,tag⟩ := cl.tag_l k 0 pu
        exact .inl ⟨pu,x,(pair _).mpr ⟨xu,.inl ⟨p,pu,tag,pd⟩⟩,tag⟩
      haveₛ⟨t,tu,key⟩ := tags p pd pw pu
      haveₛ⟨x,xu,tag⟩ := cl.tag_l k 1 tu
      exact .inr ⟨t,tu,key,x,(pair _).mpr ⟨xu,.inr
        ⟨t,tu,tag,(row t).mpr ⟨tu,p,key,pd⟩⟩⟩,tag⟩
    rintro (⟨pu,x,xb,tag⟩ | ⟨t,tu,key,x,xb,tag⟩)
    · apply (same _ (spec.2.1 _ pu)).mp
      rcases ((pair _).mp xb).2 with ⟨s,_,code,sd⟩ | ⟨s,_,code,_⟩
      · exact (code.unique_l k tag).2 ▸ sd
      · exact (Nat.one_ne_zero (code.unique_l k tag).1).elim
    rcases ((pair _).mp xb).2 with ⟨s,_,code,_⟩ | ⟨s,_,code,st⟩
    · exact (Nat.zero_ne_one (code.unique_l k tag).1).elim
    obtain rfl := (tag.unique_l k code).2
    haveₛ⟨_,q,tg,qd⟩ := (row _).mp st
    have pw := spec.1.1 .opair δ t δ dw (spec.2.1 _ tu) dw p (rd_opair_value_l Z.1 key)
    exact (same _ pw).mp (I.unique tg key ▸ qd)
  have out : ¬ M.mem δ U := fun du => KP.mem_irrefl_d k δ ((ht _).mpr ⟨du,od⟩)
  exact ⟨P,T,B,cut,level,next,row,pair,app,app.mem_l Z out pair.tags_l oa level ht
    (fun p h => ((pair _).mp h).1) next⟩

end YesMetaZFC.SetTheory.InnerModel
