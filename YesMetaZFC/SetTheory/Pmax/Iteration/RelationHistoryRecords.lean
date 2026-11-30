import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryCountable
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationSuccessorRecord

/-! # 原迭代上实际统一的后继档案 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (hKP : M.Models KP) in
set_predicate Il_history_record_d / il_history_record_m (S ω L C Q G z κ J H i p) in M using hKP, hKP.1, (kp_pair_l hKP) :=
  ⟪∃ k g j d I₀ a X R b Y T f,
    KP.succ0_sat_l(i,k) ∧ rd_entry0_sat_l(i,g,H) ∧ It_map_d(G,z,k,j) ∧
    rd_entry0_sat_l(κ,d,j) ∧ rd_entry0_sat_l(J,I₀,j) ∧
    rd_entry0_sat_l(k,a,Q) ∧ Smdl0_d(a,X,R) ∧ rd_entry0_sat_l(i,b,Q) ∧
    It_map_d(G,k,i,f) ∧ Il_succ_record0_d(S,p,ω,L,C,X,R,d,I₀,g,b,Y,T,f)⟫

variable (ZC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l ZC
local notation "kp" => ZF.modelsKP (ZFC.models_zf_l ZC)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))

/-- 沿原阶段图选出一张实际档案表。定义域恰为原后继阶段，只有后继的源行需要可数。 -/
theorem il_history_records_collect_l {ω L C P α T Q G z c X R κ J H : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T Q G)
    (linear : ∀ k i, M.mem i α → M.mem k i → Rd_entry_d k i T)
    (hz : M.mem z α) (empty : ∀ x, ¬ M.mem x z)
    (root : Rd_entry_d z c Q) (src : Smdl_d I c X R) (κX : M.mem κ X) (JX : M.mem J X)
    (kX : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (theory : Sc_theory_d I ω X R) (uniform : Sc_uniform_d I ω X R κ)
    (steps : Il_input_successors_d Z ω α Q G z κ J H)
    (count : ∀ i k a A R, M.mem i α → M.SuccessorOf i k → Rd_entry_d k a Q → Smdl_d I a A R →
      M.CardinalLessOrEqual I A ω)
    (prod : M.IsCartesianProduct I P ω ω) (ops : M.IsCartesianProduct I L ω P) (codes : Scode_d I ω C) :
    ∃ D W A S, (∀ i, M.mem i D ↔ M.mem i α ∧ ∃ k, M.SuccessorOf i k) ∧
      M.IsSetFunctionFromTo I A D W ∧ M.IsRangeOf I W A ∧
      M.TransitiveSet S ∧ M.MemberSubset W S ∧
      ∀ i p, Rd_entry_d i p A → Il_history_record_d kp S ω L C Q G z κ J H i p := by
  have ext : Rf_ext_d I X R := fun x hx y hy eq => congrArg Subtype.val
    (kX.1.eq_of_same_members ⟨x,hx⟩ ⟨y,hy⟩ (fun s => eq s.val s.property))
  let σ : Env M 0 := ⟨Fin.elim0,fun _ => z⟩
  let succ : UnarySchema 0 := {code := closedₛ .existsE (KP.succ0_m (.bound 1) .newest)}
  obtain ⟨D,dom⟩ := ZF.separation_exists_d Z succ σ α
  have read i : M.mem i D ↔ M.mem i α ∧ ∃ k, M.SuccessorOf i k :=
    (dom i).trans (and_congr_right fun _ => by
      simp only [schema_read, succ, Formula.satisfies_exists_iff, KP.succ0_sat_l Z.1]
      rfl)
  let ρ : Env M 9 := ⟨fun i => [ω,L,C,Q,G,z,κ,J,H].get i,fun _ => z⟩
  let φ : BinarySchema 9 := {
    code := closedₛ .existsE (il_history_record_m .newest (.bound 3) (.bound 4) (.bound 5) (.bound 6)
      (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 2) (.bound 1)) }
  have spec i p : φ.denote ρ i p ↔ ∃ S, Il_history_record_d kp S ω L C Q G z κ J H i p := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,il_history_record_sat_l kp]
    rfl
  have pick i (iD : M.mem i D) : ∃ p, φ.denote ρ i p := by
    obtain ⟨iα,k,sk⟩ := (read i).mp iD
    have ki := sk.predecessor_mem
    have kα := diag.order.ordinal.transitive i iα k ki
    obtain ⟨a,A,R',ka,ma⟩ := diag.model_l Z kα
    obtain ⟨b,B,T',ib,mb⟩ := diag.model_l Z iα
    obtain ⟨j,zj⟩ := diag.map_l Z (il_root_edge_l ZC diag.order linear hz empty kα)
    obtain ⟨f,kf⟩ := diag.map_l Z (linear k i iα ki)
    have mp := diag.elementary z k j c X R a A R' zj root ka src ma
    obtain ⟨d,dA,κd⟩ := mp.1.1.2.2 κ κX
    obtain ⟨J',_,JJ⟩ := mp.1.1.2.2 J JX
    obtain ⟨g,ig,readStep⟩ := steps.2 i k iα sk
    have step := readStep j d J' a A R' b B T' f zj κd JJ ka ma ib mb kf
    have kA := mp.native_models_l Z hw src ma kX
    have th := theory.map_l I Z hw src ma mp
    have un := il_uniform_image_l Z hw src ma ext (mp.extensional_l Z hw src ma ext) mp κd uniform
    obtain ⟨p,pack⟩ := il_succ_record0_exists_l Z hw ma dA kA th un prod ops codes
      (count i k a A R' iα sk ka ma) step
    obtain ⟨s,sing⟩ := KP.exists_singleton kp p
    obtain ⟨S,tc⟩ := ZF.tc_exists_l I Z s
    have sp := tc.1 s tc.2.1 p ((sing p).mpr rfl)
    exact ⟨p,(spec i p).mpr ⟨S,k,g,j,d,J',a,A,R',b,B,T',f,sk,ig,zj,κd,JJ,ka,
      (smdl0_iff_l kp).mpr ma,ib,kf,pack S tc.1 sp⟩⟩
  obtain ⟨L₀,collect⟩ := ZF.collection_exists_d Z φ ρ D pick
  obtain ⟨A,fn,selected⟩ := ZFC.uniformize_formula_l I ZC φ ρ (X := D) (Y := L₀) collect
  obtain ⟨W,ran⟩ := ZF.exists_range_of_setFunction Z I fn.1 fn.2.1
  have fs : M.IsSetFunctionFromTo I A D W := ⟨fn.1,fn.2.1,fun i iD => by
    obtain ⟨p,_,ip⟩ := fn.2.2 i iD
    exact ⟨p,(ran p).mpr ⟨i,ip⟩,ip⟩⟩
  obtain ⟨S,tc⟩ := ZF.tc_exists_l I Z W
  have inc : M.MemberSubset W S := fun p hp => tc.1 W tc.2.1 p hp
  refine ⟨D,W,A,S,read,fs,ran,tc.1,inc,fun i p ip => ?_⟩
  obtain ⟨U,k,g,j,d,J',a,A',R',b,B,T',f,sk,ig,zj,κd,JJ,ka,ma,ib,kf,w,_,proof⟩ :=
    (spec i p).mp (selected i p ip)
  have tuple : Rt_tuple_d w p := proof.1
  exact ⟨k,g,j,d,J',a,A',R',b,B,T',f,sk,ig,zj,κd,JJ,ka,ma,ib,kf,
    w,Rt_tuple_d.members_l (k := 19) (v := w) tuple tc.1 (inc p ((ran p).mpr ⟨i,ip⟩)),proof⟩

/-- 可数长度和可数根给出可数档案值域。 -/
theorem il_history_records_l {ω L C P α T Q G z c X R κ J H : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T Q G)
    (linear : ∀ k i, M.mem i α → M.mem k i → Rd_entry_d k i T)
    (hz : M.mem z α) (empty : ∀ x, ¬ M.mem x z)
    (root : Rd_entry_d z c Q) (src : Smdl_d I c X R) (κX : M.mem κ X) (JX : M.mem J X)
    (kX : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (theory : Sc_theory_d I ω X R) (uniform : Sc_uniform_d I ω X R κ)
    (steps : Il_input_successors_d Z ω α Q G z κ J H) (limits : Il_input_limits_d Z α Q G)
    (sizeα : M.CardinalLessOrEqual I α ω) (sizeX : M.CardinalLessOrEqual I X ω)
    (prod : M.IsCartesianProduct I P ω ω) (ops : M.IsCartesianProduct I L ω P) (codes : Scode_d I ω C) :
    ∃ D W A S, (∀ i, M.mem i D ↔ M.mem i α ∧ ∃ k, M.SuccessorOf i k) ∧
      M.IsSetFunctionFromTo I A D W ∧ M.IsRangeOf I W A ∧ M.CardinalLessOrEqual I W ω ∧
      M.TransitiveSet S ∧ M.MemberSubset W S ∧
      ∀ i p, Rd_entry_d i p A → Il_history_record_d kp S ω L C Q G z κ J H i p := by
  have count := il_input_rows_countable_l ZC hw diag linear hz empty root src κX JX kX steps limits sizeα sizeX
  obtain ⟨D,W,A,S,dom,fs,ran,tr,inside,check⟩ := il_history_records_collect_l ZC hw diag linear hz empty root src
    κX JX kX theory uniform steps (fun i k a Y R iα sk => count k a Y R
      (diag.order.ordinal.transitive i iα k sk.predecessor_mem)) prod ops codes
  obtain ⟨a,da⟩ := ZF.exists_inclusionInjection Z I (fun i id => ((dom i).mp id).1)
  obtain ⟨b,ab⟩ := sizeα
  have countW := ZF.ordinal_image_bound_l I Z (hw.isOrdinal kp)
    (ZF.exists_compositionInjection Z I da ab) fs
    (fun p pW => ((ran p).mp pW).imp fun _ e => ⟨fs.input_mem_of_pairMember e,e⟩)
  exact ⟨D,W,A,S,dom,fs,ran,countW,tr,inside,check⟩

end YesMetaZFC.SetTheory.Pmax
