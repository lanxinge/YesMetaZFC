import YesMetaZFC.SetTheory.Pmax.Condition.HistoryLimit
import YesMetaZFC.SetTheory.Pmax.Condition.HistoryCommonPrefix
import YesMetaZFC.SetTheory.Pmax.Iteration.LimitExternalWellFounded
import YesMetaZFC.SetTheory.Pmax.Closure.GenericOrdinalWellFounded

/-! # 共尾于正则 ω₁ 的原末商及下降列 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

/-- 实际原末商、全部极限入腿和追加的历史表。原商中不存在模型内的 ω 下降图。 -/
def Co_raw_terminal_d (ω Ω z c κ J T Q G H : M.Domain) : Prop :=
  ∃ β T' Q' G' d Y S P O, M.SuccessorOf β Ω ∧ It_diagram_d I ω β T' Q' G' ∧
    (∀ i k, M.mem k β → M.mem i k → Rd_entry_d i k T') ∧
    Il_input_successors_d Z ω β Q' G' z κ J H ∧ Il_input_limits_d Z β Q' G' ∧
    Rd_entry_d Ω d Q' ∧ It_cone_d I ω Ω Q G d Y S P ∧ Wc_ext_d Y S ∧
    Rd_entry_d z c Q' ∧ (∀ i k, M.mem k Ω → (Rd_entry_d i k T ↔ Rd_entry_d i k T')) ∧
    (∀ i, M.mem i Ω → Co_history_stage_same_d i Q Q' G G' H H) ∧
    (∀ i f, M.mem i Ω → (It_map_d G' i Ω f ↔ Rd_entry_d i f P)) ∧
    (∀ f, ¬ Il_descent_d ω Y S f) ∧
    (∀ b, M.mem b O ↔ M.mem b Y ∧ ∃ i x, Co_terminal_ord_rep_d P i x b) ∧ Wf_rel_d O S

private theorem co_transitive_no_descent_l {ω c X R f : M.Domain} (hw : M.IsOmega ω)
    (m : Smem_d I c X R) (h : Il_descent_d ω X R f) : False := by
  let fn := fn0_function_l K h.1
  obtain ⟨B,ran⟩ := ZF.exists_range_of_setFunction Z I fn.1 fn.2.1
  obtain ⟨o,_,ow⟩ := hw.1.1
  obtain ⟨a,_,oa⟩ := fn.2.2 o ow
  obtain ⟨x,xB,min⟩ := KP.mem_minimal_exists_d K ⟨a,(ran a).mpr ⟨o,oa⟩⟩
  obtain ⟨i,ix⟩ := (ran x).mp xB
  have iw := fn.input_mem_of_pairMember ix
  obtain ⟨j,s,jw⟩ := hw.1.2 i iw
  obtain ⟨y,yX,jy⟩ := fn.2.2 j jw
  exact min y ((ran y).mpr ⟨j,jy⟩)
    ((m.2 y x).mp (h.2 i iw j jw s x (fn.output_mem_of_pairMember ix) y yX ix jy)).2.2

/-- 所有实际 ω 下降图在同一个真实的早期行中反拉。 -/
theorem co_generic_terminal_no_descent_l {ω Ω z c κ J T Q G H d Y S P : M.Domain} (hw : M.IsOmega ω)
    (hΩ : M.IsHartogsNumber I Ω ω) (reg : M.IsRegularCardinal I Ω)
    (hist : Co_trans_history_d Z ω z c κ J Ω T Q G H) (cone : It_cone_d I ω Ω Q G d Y S P) :
    ∀ f, ¬ Il_descent_d ω Y S f := by
  obtain ⟨β,T',Q',G',hβ,diag,lin,steps,limits,models,legs,tip,bd⟩ :=
    co_history_add_limit_l Z hw reg.isLimitOrdinal hist.diagram hist.linear hist.steps hist.limits cone
  intro f desc
  obtain ⟨w,id⟩ := ZF.exists_identityBijection Z I ω
  have wΩ := (hΩ.2 ω (hw.isOrdinal K)).mpr ⟨w,id.1⟩
  obtain ⟨i,b,B,U,_,g,iΩ,ib,m,_,down,_⟩ :=
    il_limit_descent_pull_l Z hw reg wΩ diag lin limits bd cone.model desc
  have old : Rd_entry_d i b Q :=
    ((models i b).mp ib).resolve_right (fun e => KP.mem_irrefl_d K Ω (e.1 ▸ iΩ))
  obtain ⟨C,V,_,s⟩ := hist.model_l Z old
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I s.1 m
  exact co_transitive_no_descent_l Z hw s down

/-- 同一原成员商追加到 Ω 处，全部原腿及逐阶段的历史保留。
    任何实际下降列沿一个共同早期入腿回到传递行，由该行中的 Foundation 排除。 -/
theorem co_generic_raw_terminal_l {ω Ω z c κ J T Q G H : M.Domain} (hw : M.IsOmega ω)
    (hΩ : M.IsHartogsNumber I Ω ω) (reg : M.IsRegularCardinal I Ω)
    (hist : Co_trans_history_d Z ω z c κ J Ω T Q G H) :
    Co_raw_terminal_d Z ω Ω z c κ J T Q G H := by
  have lim := reg.isLimitOrdinal
  have branch := co_linear_full_l Z.1 hist.diagram.order hist.linear
  obtain ⟨L,A,p,D,R,q,d,Y,S,_,system,elem,raw,model⟩ :=
    it_branch_data_l Z hw hist.diagram branch lim.2.1
  obtain ⟨e,ident,read⟩ := smap_identity_l I Z (X := Y) (c := d) hw
  obtain ⟨P,_,cone,_,_,_⟩ := it_limit_cone_l Z hw hist.diagram branch.subset system elem raw model model ident
    (fun y hy => ⟨y,hy,(read y y).mpr ⟨hy,rfl⟩⟩)
  obtain ⟨β,T',Q',G',hβ,diag,lin,steps,limits,models,legs,tip,bd⟩ :=
    co_history_add_limit_l Z hw lim hist.diagram hist.linear hist.steps hist.limits cone
  obtain ⟨X,R₀,tr,src⟩ := hist.model_l Z hist.first
  have zΩ := (hist.diagram.model_domain z).mpr ⟨c,hist.first⟩
  obtain ⟨j,zj⟩ := (cone.domain z).mp zΩ
  have em := cone.elementary z j c X R₀ zj hist.first src.1
  have ext := em.extensional_l Z hw src.1 model (rf_ext_mem_l I Z.1 tr src)
  have good := co_generic_terminal_no_descent_l Z hw hΩ reg hist cone
  obtain ⟨O,ord,well⟩ := co_terminal_ordinal_wf_l Z hw hist.diagram cone good
  refine ⟨β,T',Q',G',d,Y,S,P,O,hβ,diag,lin,steps,limits,bd,cone,ext,(models z c).mpr (.inl hist.first),?_,?_,tip,good,ord,well⟩
  · intro i k kΩ
    have kβ := (hβ k).mpr (.inl kΩ)
    exact ⟨fun old => (hist.diagram.order.forward i k old).elim
        (fun eq => eq.symm ▸ diag.order.refl k kβ) (lin i k kβ),
      fun new => (diag.order.forward i k new).elim
        (fun eq => eq.symm ▸ hist.diagram.order.refl k kΩ) (hist.linear i k kΩ)⟩
  · intro i iΩ
    exact ⟨fun a => ⟨fun h => (models i a).mpr (.inl h),fun h =>
        ((models i a).mp h).resolve_right (fun e => KP.mem_irrefl_d K Ω (e.1 ▸ iΩ))⟩,
      fun k _ f => (legs k i f iΩ).symm,fun _ => Iff.rfl⟩

end YesMetaZFC.SetTheory.Pmax
