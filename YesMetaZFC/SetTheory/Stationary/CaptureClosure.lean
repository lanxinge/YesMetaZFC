import YesMetaZFC.SetTheory.Stationary.CaptureSequence
import YesMetaZFC.SetTheory.Stationary.CaptureFairness
import YesMetaZFC.SetTheory.Stationary.CaptureUnion

/-! # 一个低塔上的完整公平捕获闭包

从当前可数初等壳实际生成内部 ω 运行，再取其壳坐标的并。
每个在并中出现的任务都有出生行和服务轮；冻结支撑保证其捕获见证传到并壳。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local notation "Z₀" => ZFC.models_zf_l hZFC
local notation "𝕀" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))

/-- 有实际运行图的递增完整初等壳，其内部并仍可数且完整初等。 -/
theorem cs_union_l {ω V H F g Q : M.Domain} (hω : M.IsOmega ω)
    (run : Cs_run_d 𝕀 ω V H F g Q) :
    ∃ A Y, M.IsUnionOf Y A ∧
      (∀ X, M.mem X A ↔ ∃ (i r : M.Domain) (v : Fin 4 → M.Domain),
        Rd_entry_d i r g ∧ Rt_tuple_d v r ∧ v 1 = X) ∧
      Bh_elem_d 𝕀 ω H Y ∧ M.CardinalLessOrEqual 𝕀 Y ω := by
  have state {i r} {v : Fin 4 → M.Domain} (hr : Rd_entry_d i r g) (tuple : Rt_tuple_d v r) :
      Cs_state_d 𝕀 ω V H F v := by
    obtain ⟨w,pack,data⟩ := run.state i r hr
    exact rt_tuple_inj_l pack tuple ▸ data
  obtain ⟨P,power⟩ := ZF.exists_powerSet Z₀ H
  obtain ⟨E,fn₀,entry⟩ := rt_coordinate_l Z₀ (1 : Fin 4) (fn0_of_function_l (ZF.modelsKP Z₀) run.function)
    (fun i r hr => (run.state i r hr).imp fun v h => h.1)
    (fun i r v hr tuple => (power (v 1)).mpr ((state hr tuple).1.subset_l 𝕀))
  have decode {i X} (edge : Rd_entry_d i X E) : ∃ r, ∃ v : Fin 4 → M.Domain,
      Rd_entry_d i r g ∧ Rt_tuple_d v r ∧ v 1 = X := by
    obtain ⟨r,hr,v,pack,eq⟩ := (entry i X).mp edge
    exact ⟨r,v,hr,pack,eq⟩
  obtain ⟨A,Y,range,union,elem,count⟩ := bh_chain_union_l 𝕀 hZFC hω (fn0_function_l (ZF.modelsKP Z₀) fn₀) (by
    intro i X edge
    obtain ⟨r,v,hr,pack,rfl⟩ := decode edge
    exact ⟨(state hr pack).1,(state hr pack).2.1⟩) (by
      intro i j X W ij hi hj
      obtain ⟨r,v,hr,vr,rfl⟩ := decode hi
      obtain ⟨s,w,hs,ws,rfl⟩ := decode hj
      exact (run.keep_l 𝕀 Z₀ hω ij hr hs vr ws).2.1)
  refine ⟨A,Y,union,fun X => (range X).trans ?_,elem,count⟩
  constructor
  · rintro ⟨i,edge⟩
    obtain ⟨r,v,hr,vr,eq⟩ := decode edge
    exact ⟨i,r,v,hr,vr,eq⟩
  · rintro ⟨i,r,v,hr,vr,rfl⟩
    exact ⟨i,(entry i (v 1)).mpr ⟨r,hr,v,vr,rfl⟩⟩

/-- 单个 Woodin 反射选择图给出对全部新增低塔任务闭合的真实初等扩壳。 -/
theorem cs_close_l {ω χ H δ V A B F X a : M.Domain}
    (hω : M.IsOmega ω) (regular : M.IsRegularCardinal 𝕀 χ) (above : M.mem ω χ) (hH : H_d 𝕀 χ H)
    (limit : M.IsLimitOrdinal δ) (rank : V_d 𝕀 δ V)
    (fn : M.IsSetFunctionFromTo 𝕀 F A B)
    (ready : ∀ D a p, M.MemberSubset D V → M.mem a V → Ct_predense_d 𝕀 ω V D → KPair_d M p D a → M.mem p A)
    (select : ∀ D a p r, KPair_d M p D a → Rd_entry_d p r F → Cp_reply_d 𝕀 ω δ D a r)
    (elementary : Bh_elem_d 𝕀 ω H X) (small : M.CardinalLessOrEqual 𝕀 X ω)
    (hw : M.mem ω X) (hF : M.mem F X) (ha : M.mem a X) (haV : M.mem a V) :
    ∃ Y, Bh_elem_d 𝕀 ω H Y ∧ M.CardinalLessOrEqual 𝕀 Y ω ∧ M.MemberSubset X Y ∧
      (∀ x, M.mem x a → (M.mem x Y ↔ M.mem x X)) ∧
      ∀ D, M.mem D Y → M.MemberSubset D V → Ct_predense_d 𝕀 ω V D → Ch_capture_d D Y := by
  obtain ⟨o,v,empty,depth,hX,ha',initial⟩ := cs_start_l hZFC hω elementary small hw hF ha haV
  obtain ⟨Q,g,r₀,tuple₀,fn₀,zero,states,links⟩ :=
    cs_sequence_l hZFC hω regular above hH limit rank fn ready select initial
  have run : Cs_run_d 𝕀 ω V H F g Q := ⟨fn₀,states,links,by
    intro i r w hi hr pack
    have eq := Z₀.1.eq_of_same_members i o (fun x => ⟨fun h => (hi x h).elim,fun h => (empty x h).elim⟩)
    subst i
    have eq := fn₀.1.2 o r r₀ hr (zero o empty)
    subst r
    exact rt_tuple_inj_l tuple₀ pack ▸ depth⟩
  obtain ⟨C,Y,union,read,elem,count⟩ := cs_union_l hZFC hω run
  have initialKeep := run.protect_l 𝕀 Z₀ hω union read (zero o empty) tuple₀
  refine ⟨Y,elem,count,hX ▸ initialKeep.1,ha' ▸ hX ▸ initialKeep.2,?_⟩
  intro D hDY hDV dense
  obtain ⟨W,hW,hDW⟩ := (union D).mp hDY
  obtain ⟨i,r,v,hr,pack,rfl⟩ := (read W).mp hW
  obtain ⟨_,_,j,_,t,_,w,_,_,_,_,ht,_,tw,done⟩ := run.hit_l 𝕀 Z₀ hω hr pack hDW hDV dense
  obtain ⟨into,trace⟩ := run.protect_l 𝕀 Z₀ hω union read ht tw
  obtain ⟨b,hbD,hbW,_,bound,s,hs,hit⟩ := done
  exact ⟨b,hbD,into b hbW,s,hs,fun x hx => into x (hit.1 x hx),hit.2.1,
    fun z hz x hx hxY => hit.2.2 z hz x hx ((trace x (bound z hz x hx)).mp hxY)⟩

end YesMetaZFC.SetTheory.Stationary
