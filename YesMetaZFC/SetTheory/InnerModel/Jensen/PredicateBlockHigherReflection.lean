import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBlockFirstReflection
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBlockElementarity
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeNextQuery

/-! # 由后继行真表恢复前级全部存在块
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j γ i x y a b r A V n z t h D F : M.Domain}
variable {q p u v w α β m u' v' w' E B B' s T U W A' a' b' ρ σ : M.Domain}
variable {τ ν θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 后继行任一非空低界处的真表可以一次读取前一行全部单表存在块。
先读内部程序再编回任意元数的公式，赋值 s 不必在该序数界中。 -/
theoremₛ Rth_lift_d.blocks_l (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (lx : Ja_value_d A' α X) (ob : M.IsOrdinal γ) (ly : Ja_value_d B' γ Y)
    (sx : Spred_d I c X A R) (sy : Spred_d I e Y B S)
    (cx : Ra_closed_d A X) (cy : Ra_closed_d B Y)
    (low : M.MemberSubset σ X) (sub : M.MemberSubset τ Y)
    (map : Ra_delta_map_d k X Y j)
    (lev : Rth_level_d k ω c X θ n D ρ)
    (next : Rth_next_d k ω c X θ V σ D) (next' : Rth_next_d k ω e Y β W τ E)
    (lift : Rth_lift_d j D ρ E ν) (ar : M.mem a ρ) (xa : M.mem x a)
    (ord : M.IsOrdinal a) (ax : M.mem a X) : Rg_map_d sx sy V σ W τ j := by
  have tx := ja_value_trans_l K lx
  have ty := ja_value_trans_l K ly
  have fn := map.inject.1
  have xx := tx _ ax _ xa
  chaseₛ [fn] at a as ⟨b,by',ab⟩
  chaseₛ [fn] at x as ⟨y,_,xy⟩
  have ord' : M.IsOrdinal b := by
    transferₛ from ord via map.delta using [ab,k,KP.ord0_delta_l] reading KP.ord0_sat_l
  have yb : M.mem y b := by transferₛ from xa via map.delta using [xy,ab] reading Formula.satisfies_mem_iff
  haveₛ⟨φ,pr,cl,read⟩ := rg_sentence_formula_l Z (M := M)
  haveₛ⟨t,tt,query,query'⟩ := map.column_l Z hw sx sy tx ty cx.1 cy.1 pr cl
    (Φ := Rg_sentence_d sx) (Ψ := Rg_sentence_d sy) (read sx tx) (read sy ty)
  apply Rgi_map_d.blocks_l Z hw tx ty cx.1 cy.1 sx sy low sub map
  intro z m F r code i iw u u' v v' s h uu vv sh
  have ss := fn.input_mem_of_pairMember sh
  have hh := fn.output_mem_of_pairMember sh
  have zz := map.fixed_program_l Z hw tx cx.1 ss code.1
  have ix := cx.1.naturals_l Z hw ss _ iw
  have ii := map.natural_l Z hw tx iw ix
  haveₛ⟨w,wx,key⟩ := cx.1.pair_l k (fn.input_mem_of_pairMember uu) (fn.input_mem_of_pairMember vv)
  chaseₛ [fn] at w as ⟨w',wy,ww⟩
  have pair : KPair_d M w' u' v' := by
    transferₛ from key via map.delta using [ww,uu,vv,kpair0_delta_l] reading kpair0_sat_l
  haveₛ⟨p,tag⟩ := rd_quad_exists_l k w z i s
  have px := tag.closed_l k cx.1 wx (fn.input_mem_of_pairMember zz) ix ss
  chaseₛ [fn] at p as ⟨q,_,pq⟩
  have pack := se_quad_l.mpr tag
  have pack' : Se_quad_d q w' z i h := by
    transferₛ from pack via map.delta using [pq,ww,zz,ii,sh,se_quad_delta_l] reading se_quad_sat_l
  haveₛ⟨T,U,left,tu,right⟩ := lift.tables_l lev fn ar ab pq
  have one := query.program_l Z sx hw oa lx cx low next code iw ss wx pack left ord (tx _ ax) xa
  have two := query'.program_l Z sy hw ob ly cy sub next' code iw hh wy pack' right ord' (ty _ by') yb
  have bit : Rd_entry_d x t T ↔ Rd_entry_d y t U := by
    transferₛ via map.delta using [xy,tt,tu,rd_entry0_delta_l] reading rd_entry0_sat_l
  have same := one.symm.trans (bit.trans two)
  constructor
  · rintro ⟨a',_,key',hit⟩
    obtain rfl := I.unique key key'
    exact ⟨_,wy,pair,same.mp hit⟩
  rintro ⟨b',_,pair',hit⟩
  obtain rfl := I.unique pair pair'
  exact ⟨_,wx,key,same.mpr hit⟩

end YesMetaZFC.SetTheory.InnerModel
