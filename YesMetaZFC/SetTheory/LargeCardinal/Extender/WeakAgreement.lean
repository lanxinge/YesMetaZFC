import YesMetaZFC.SetTheory.LargeCardinal.Extender.WeakReturn

/-! # 共用后继层时零次商不增加临界点子集
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y R j d γ f g P i a A V n z t h H D D' F p : M.Domain}
variable {α B L U W N θ K C : M.Domain}

/-- 弱可顺从性所需的幂集方向。允许两个传递载体都不是对方的子集。 -/
def Ew_weak_d (d X Y : M.Domain) : Prop :=
  ∀ V, M.mem V Y → M.MemberSubset V d → M.mem V X

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 扩张子图只须属于供体 N。支撑函数 f 可能不在 N，
但它在 d 上的成员关系是 H 内两集合乘积的子集，因而可从 H 送入 N。 -/
theoremₛ Eg_edge_d.weak_l (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d A α X)
    (ot : M.IsOrdinal θ) (lh : InnerModel.Ja_value_d C θ H)
    (og : M.IsOrdinal γ) (ln : InnerModel.Ja_value_d B γ N)
    (old : Ra_agree_d d H X) (owner : Ra_agree_d d H N)
    (fn : M.mem F N) (edge : Eg_edge_d k ω X Y j d L F) :
    Ew_weak_d d X Y := by
  have map := edge.map
  have dh := old.index
  have dx := old.sub _ dh
  have ch := (ja_value_closed_l K ot lh).1
  haveₛ⟨_,crit,sub⟩ := edge.critical
  intro z zy zd
  haveₛ⟨n,nw,a,inj,f,fx,fun',g,fg,az⟩ := (edge.hull.read z).mp zy
  haveₛ⟨D,inH,space⟩ := (ja_generated_source_l Z hw ot lh dh).space n nw
  have inX := old.sub _ inH
  haveₛ⟨D',_,dd⟩ := map.inject.1.2.2 _ inX
  have power := edge.src.space_l Z hw map crit.image nw space dd
  have ad := (power a).mpr (inj.1.mono_target_l sub)
  haveₛ⟨R,rx,small,entry⟩ := ja_members_l Z oa lx inX dx fx
  haveₛ⟨P,ph,prod⟩ := ch.exists_l k .prod inH dh inH
  have rh := old.subset_l k ch edge.src.closed ph rx (fun p pr => (prod _).mpr (small _ pr))
  haveₛ⟨W,aw,_⟩ := (edge.trace n nw a inj D inX).mpr ⟨fun _ t => (space _).mp t,D',dd,ad⟩
  have an := (rd_entry_transitive_l (ja_value_trans_l K ln) fn aw).1
  haveₛ⟨V,vn,read⟩ := eg_column_set_l Z og ln (owner.sub _ dh) (owner.sub _ rh) fn an
  have eq : z = V := by
    refine Z.1.eq_of_same_members z V fun i => ?_
    by_cases id' : M.mem i d
    · have ix := edge.src.transitive _ dx _ id'
      haveₛ⟨U,ux,fiber⟩ := edge.src.closed.exists_l k .fiber rx ix rx
      have hit := edge.column_l Z nw inj space dd ad (fun'.at_l Z.1 space) fg az
        (crit.fixed _ id') ux (fun t => (fiber t).trans (entry t i id'))
      exact hit.trans ((read i U fiber).trans (and_iff_right id')).symm
    haveₛ⟨U,fiber⟩ := rd_fiber_exists_l k R i
    exact iff_of_false (fun h => id' (zd i h)) (fun h => id' ((read i U fiber).mp h).1)
  exact old.sub _ (owner.power _ (eq.symm ▸ vn) zd)

end YesMetaZFC.SetTheory.LargeCardinal
