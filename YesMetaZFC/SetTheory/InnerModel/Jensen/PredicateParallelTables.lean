import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParallelBound
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaReflection

/-! # 两侧真表由同一张源内函数给出
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j γ γ' f f' g a A V n h D D' v α β : M.Domain}
variable {E E' B B' T T' A' ρ τ θ K C l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {sx : Spred_d I c X A R} {sy : Spred_d I e Y B S}
    {g h : Ru_kind M} (lang : Rj_lang_d k X Y j g h)
    {Φ Ψ Φ' Ψ' : M.Domain → M.Domain → Prop}
include Z lang

/-- 变参数真表的共同代表。先把可能的条目放入一个早于投射层的容器 T，
再把输入集 D 与 T 一同编号。所得 f 是源内函数，故可直接取像。 -/
theoremₛ Rth_lift_d.parallel_l (hw : M.IsOmega ω) (lx : Ra_level_d A' X) (ly : Ra_level_d B' Y)
    (cx : Ra_closed_d A X) (cy : Ra_closed_d B Y) (low : g.low X) (sub : h.low Y)
    (src : Rk_prev_d k ω c X θ E g) (dst : Ru_row_d k ω e Y β E' h)
    (ot : M.IsOrdinal θ) (ob : M.IsOrdinal β)
    (lev : Rth_level_d k ω c X θ n E ρ) (out : Rth_level_d k ω e Y β n E' τ)
    (lift : Rth_lift_d j E ρ E' τ) (wx : M.mem ω X)
    (lb : M.IsLimitOrdinal α) (lv : Ja_value_d C α V) (ht : Ra_height_d ρ V) (vx : M.MemberSubset V X)
    (dv : M.mem D V) (dd : Rd_entry_d D D' j) (gr : M.mem γ ρ) (gg : Rd_entry_d γ γ' j)
    (first : Rj_def_d sx sy j g h (l := 2) (fun v => Φ (v 0) (v 1)) (fun v => Φ' (v 0) (v 1)))
    (second : Rj_def_d sx sy j g h (l := 2) (fun v => Ψ (v 0) (v 1)) (fun v => Ψ' (v 0) (v 1))) :
    ∃ f f', Rd_entry_d f f' j ∧ Fn0_d D X f ∧ Fn0_d D' Y f' ∧
      Rj_tables_d X E γ f Φ Ψ ∧ Rj_tables_d Y E' γ' f' Φ' Ψ' := by
  have map := lang.map
  haveₛ⟨a,ab,T,lt,gt⟩ := (ja_limit_l K lb lv _).mp ((ht _).mp gr).1
  have tv := ja_value_mem_l K ab lt lv
  have box : Rj_box_d ω γ T := ⟨(ja_value_closed_l K (lb.1.mem ab) lt).1,
    ja_nat_subset_l Z hw lt gt,ja_value_trans_l K lt _ gt⟩
  haveₛ⟨T',_,tt⟩ := map.inject.1.2.2 _ (vx _ tv)
  have box' : Rj_box_d ω γ' T' := by
    transferₛ from box via map.delta using [map.omega_l k Z hw wx,gg,tt,k,rj_box_delta_l] reading rj_box_sat_l
  have query := lang.query_l Z hw lx ly cx cy low sub first second
  haveₛ⟨f,f',ff,left,right⟩ := lift.fibers_l Z lang hw lx cx cy.1 low sub src dst ot lev lb lv ht vx dv tv dd tt
    (Φ := Rj_query_d k ω c X g Φ Ψ) (Ψ := Rj_query_d k ω e Y h Φ' Ψ') query
  exact ⟨f,f',ff,left.fn,right.fn,left.tables_l Z hw ot lev src.row gr box,
    right.tables_l Z hw ob out dst (lift.bound_l lev map.inject.1 gr gg) box'⟩

end YesMetaZFC.SetTheory.InnerModel
