import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryInput
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationSuccessorCheck
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.CountableLimit

/-! # 可数原迭代的逐行大小界 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (hKP : M.Models KP) in
private set_predicate Il_row_count_d / il_row_count_m (ω Q i) in M using hKP.1, (kp_pair_l hKP) :=
  ⟪∀ a Y R, rd_entry0_sat_l(i,a,Q) → Smdl_d(a,Y,R) → Formula.satisfies_cardinalLessOrEqual_iff(Y,ω)⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l C)
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

include C in
theoremₛ il_root_edge_l {α z T} (order : It_order_d α T)
    (linear : ∀ j i, M.mem i α → M.mem j i → Rd_entry_d j i T)
    (hz : M.mem z α) (empty : ∀ x, ¬ M.mem x z) {i} (hi : M.mem i α) :
    Rd_entry_d z i T := by
  by_cases ne : ∃ x, M.mem x i
  · balance [linear, ((order.ordinal.mem hi).empty_mem_of_nonempty kp ne empty)]
  · have eq := Z.1.eq_of_same_members i z (fun x => iff_of_false (fun h => ne ⟨x,h⟩) (empty x))
    exact eq.symm ▸ order.refl z hz

/-- 可数长原迭代的每一行都可数。
    后继取实际商投影的基数界，极限取原极限腿覆盖，不要求中间行良基。 -/
theoremₛ il_input_rows_countable_l {ω α T Q G z c X R κ J H}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T Q G)
    (linear hz empty)
    (root : Rd_entry_d z c Q) (src : Smdl_d I c X R) (κX : M.mem κ X) (JX : M.mem J X)
    (kX : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (steps : Il_input_successors_d Z ω α Q G z κ J H) (limits : Il_input_limits_d Z α Q G)
    (sizeα : M.CardinalLessOrEqual I α ω) (sizeX : M.CardinalLessOrEqual I X ω) :
    ∀ i a Y S, M.mem i α → Rd_entry_d i a Q → Smdl_d I a Y S → M.CardinalLessOrEqual I Y ω := by
  let stage i := ∀ a Y S, Rd_entry_d i a Q → Smdl_d I a Y S → M.CardinalLessOrEqual I Y ω
  intro i a Y S hi ia ms
  obtainₛ Bad, bad := ⟪j ∈ i | ¬ Il_row_count_d(ω, Q, j)⟫
  refine (diag.order.ordinal.mem hi).inductionWithin stage ⟨Bad, bad⟩ ?_ a Y S ia ms
  · intro j ord hj ih
    have jα := hj.elim (fun eq => eq ▸ hi) (diag.order.ordinal.transitive i hi j)
    intro a B V ja dst
    rcases ord.classify Z.1 with e | ⟨k,_,step⟩ | lim
    · have eq := Z.1.eq_of_same_members j z (fun x => iff_of_false (e x) (empty x))
      have ca := diag.model_function.2 z c a root (eq ▸ ja)
      have same := smdl_unique_l I src (ca.symm ▸ dst)
      exact same.1 ▸ sizeX
    · have jk := step.predecessor_mem
      have kα := diag.order.ordinal.transitive j jα k jk
      obtain_dep ⟨b,D,W,kb,mid⟩ := diag.model_l Z kα
      obtain_dep ⟨p,zp⟩ := diag.map_l Z (il_root_edge_l C diag.order linear hz empty kα)
      have mp := diag.elementary z k p c X R b D W zp root kb src mid
      obtain_dep ⟨κ',_,κp⟩ := mp.1.1.2.2 κ κX
      obtain_dep ⟨J',_,Jp⟩ := mp.1.1.2.2 J JX
      obtain_dep ⟨f,kf⟩ := diag.map_l Z (linear k j jα jk)
      obtain_dep ⟨U,_,h⟩ := steps.2 j k jα step
      obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,power,_,bij,_,_⟩ :=
        h p κ' J' b D W a B V f zp κp Jp kb mid ja dst kf
      have localKP := mp.native_models_l Z hw src mid kX
      obtain_dep ⟨data,_⟩ := (il_rel_data0_iff_l Z mid localKP.1).mpr power
      exact ZF.ordinal_image_bound_l I Z (hw.isOrdinal kp)
        (data.countable_l Z hw (ih k jk b D W kb mid)) bij.1.1 bij.2
    · obtain_dep ⟨P,cone,_⟩ := il_input_limit_l Z diag linear limits jα lim ja dst
        (fun _ _ h => h) (fun _ _ _ h => h)
      have sub := diag.order.ordinal.transitive.memberSubset jα
      obtainₛ f, fi := ⟪j ↪ α⟫ using I via sub
      obtain_dep ⟨g,gi⟩ := sizeα
      have size := ZF.exists_compositionInjection Z I fi gi
      exact cone.countable_l C hw diag sub size (fun k b D W kj kb pair => by
        obtain_dep ⟨D',W',mb⟩ := diag.models k b kb
        obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair mb.1
        exact ih k kj b D W kb mb)

end YesMetaZFC.SetTheory.Pmax
