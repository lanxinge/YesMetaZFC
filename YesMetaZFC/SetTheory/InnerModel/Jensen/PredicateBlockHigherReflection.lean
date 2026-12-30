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

/-- 同一个固定查询列读取全部程序。给定一份程序与三对实参，
两个高参数在选择支撑界和测试点之前就已确定。 -/
theoremₛ Ra_delta_map_d.probe_l (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (lx : Ja_value_d A' α X) (ob : M.IsOrdinal γ) (ly : Ja_value_d B' γ Y)
    (sx : Spred_d I c X A R) (sy : Spred_d I e Y B S)
    (cx : Ra_closed_d A X) (cy : Ra_closed_d B Y)
    (low : M.MemberSubset σ X) (sub : M.MemberSubset τ Y)
    (map : Ra_delta_map_d k X Y j)
    (next : Rth_next_d k ω c X θ V σ D) (next' : Rth_next_d k ω e Y β W τ E) :
    ∃ t, Rd_entry_d t t j ∧ ∀ z m F r, Ss1_formula_d I ω z m F r → ∀ i, M.mem i ω →
      ∀ u u' v v' s h, Rd_entry_d u u' j → Rd_entry_d v v' j → Rd_entry_d s h j →
      ∃ p q, Rd_entry_d p q j ∧
        ∀ a b x y T U, M.IsOrdinal a → Rd_entry_d a b j → M.mem x a → Rd_entry_d x y j →
          Rth_at_d D a p T → Rth_at_d E b q U →
          (Rd_entry_d x t T ↔ Rgi_program_d k ω c X V σ u v z i s) ∧
          (Rd_entry_d y t U ↔ Rgi_program_d k ω e Y W τ u' v' z i h) := by
  have tx := ja_value_trans_l K lx
  have ty := ja_value_trans_l K ly
  have fn := map.inject.1
  haveₛ⟨φ,pr,cl,read⟩ := rg_sentence_formula_l Z (M := M)
  haveₛ⟨t,tt,query,query'⟩ := map.column_l Z hw sx sy tx ty cx.1 cy.1 pr cl
    (Φ := Rg_sentence_d sx) (Ψ := Rg_sentence_d sy) (read sx tx) (read sy ty)
  refine ⟨t,tt,?_⟩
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
  refine ⟨p,q,pq,?_⟩
  intro a b x y T U ord ab xa xy left right
  have ax := fn.input_mem_of_pairMember ab
  have by' := fn.output_mem_of_pairMember ab
  have ord' : M.IsOrdinal b := by
    transferₛ from ord via map.delta using [ab,k,KP.ord0_delta_l] reading KP.ord0_sat_l
  have yb : M.mem y b := by transferₛ from xa via map.delta using [xy,ab] reading Formula.satisfies_mem_iff
  have one := query.program_l Z sx hw oa lx cx low next code iw ss wx pack left ord (tx _ ax) xa
  have two := query'.program_l Z sy hw ob ly cy sub next' code iw hh wy pack' right ord' (ty _ by') yb
  refine ⟨one.trans ?_,two.trans ?_⟩
  · refine ⟨fun hit => ⟨w,wx,key,hit⟩,?_⟩
    rintro ⟨b',_,tag',hit⟩
    exact I.unique tag' key ▸ hit
  · refine ⟨fun hit => ⟨w',wy,pair,hit⟩,?_⟩
    rintro ⟨b',_,tag',hit⟩
    exact I.unique tag' pair ▸ hit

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
  haveₛ⟨t,tt,read⟩ := map.probe_l Z hw oa lx ob ly sx sy cx cy low sub next next'
  apply Rgi_map_d.blocks_l Z hw tx ty cx.1 cy.1 sx sy low sub map
  intro z m F r code i iw u u' v v' s h uu vv sh
  haveₛ⟨p,q,pq,eval⟩ := read _ _ _ _ code _ iw _ _ _ _ _ _ uu vv sh
  haveₛ⟨T,U,left,tu,right⟩ := lift.tables_l lev fn ar ab pq
  have ⟨one,two⟩ := eval _ _ _ _ _ _ ord ab xa xy left right
  have bit : Rd_entry_d x t T ↔ Rd_entry_d y t U := by
    transferₛ via map.delta using [xy,tt,tu,rd_entry0_delta_l] reading rd_entry0_sat_l
  exact one.symm.trans (bit.trans two)

end YesMetaZFC.SetTheory.InnerModel
