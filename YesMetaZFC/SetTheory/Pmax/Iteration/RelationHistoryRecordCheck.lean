import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryCountable
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationSuccessorRecord
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.MapBounded
import YesMetaZFC.SetTheory.Ord.Arithmetic.Recursion

section _merged_0_RelationHistoryRecords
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
local_alias "Z" => ZFC.models_zf_l ZC
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l ZC)
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))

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
  obtain_dep ⟨D,dom⟩ := ZF.separation_exists_d Z succ σ α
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
    obtain_dep ⟨iα,k,sk⟩ := (read i).mp iD
    have ki := sk.predecessor_mem
    have kα := diag.order.ordinal.transitive i iα k ki
    obtain_dep ⟨a,A,R',ka,ma⟩ := diag.model_l Z kα
    obtain_dep ⟨b,B,T',ib,mb⟩ := diag.model_l Z iα
    obtain_dep ⟨j,zj⟩ := diag.map_l Z (il_root_edge_l ZC diag.order linear hz empty kα)
    obtain_dep ⟨f,kf⟩ := diag.map_l Z (linear k i iα ki)
    have mp := diag.elementary z k j c X R a A R' zj root ka src ma
    obtain_dep ⟨d,dA,κd⟩ := mp.1.1.2.2 κ κX
    obtain_dep ⟨J',_,JJ⟩ := mp.1.1.2.2 J JX
    obtain_dep ⟨g,ig,readStep⟩ := steps.2 i k iα sk
    have step := readStep j d J' a A R' b B T' f zj κd JJ ka ma ib mb kf
    have kA := mp.native_models_l Z hw src ma kX
    have th := theory.map_l I Z hw src ma mp
    have un := il_uniform_image_l Z hw src ma ext (mp.extensional_l Z hw src ma ext) mp κd uniform
    obtain_dep ⟨p,pack⟩ := il_succ_record0_exists_l Z hw ma dA kA th un prod ops codes
      (count i k a A R' iα sk ka ma) step
    obtain_dep ⟨s,sing⟩ := KP.exists_singleton kp p
    obtain_dep ⟨S,tc⟩ := ZF.tc_exists_l I Z s
    have sp := tc.1 s tc.2.1 p ((sing p).mpr rfl)
    exact ⟨p,(spec i p).mpr ⟨S,k,g,j,d,J',a,A,R',b,B,T',f,sk,ig,zj,κd,JJ,ka,
      (smdl0_iff_l kp).mpr ma,ib,kf,pack S tc.1 sp⟩⟩
  obtain ⟨L₀,collect⟩ := ZF.collection_exists_d Z φ ρ D pick
  obtain_dep ⟨A,fn,selected⟩ := ZFC.uniformize_formula_l I ZC φ ρ (X := D) (Y := L₀) collect
  obtain_dep ⟨W,ran⟩ := ZF.exists_range_of_setFunction Z I fn.1 fn.2.1
  have fs : M.IsSetFunctionFromTo I A D W := ⟨fn.1,fn.2.1,fun i iD => by
    obtain_dep ⟨p,_,ip⟩ := fn.2.2 i iD
    exact ⟨p,(ran p).mpr ⟨i,ip⟩,ip⟩⟩
  obtain_dep ⟨S,tc⟩ := ZF.tc_exists_l I Z W
  have inc : M.MemberSubset W S := fun p hp => tc.1 W tc.2.1 p hp
  refine_pack ⟨D,W,A,S,read,fs,ran,tc.1,inc,fun i p ip => ?_⟩
  obtain_dep ⟨U,k,g,j,d,J',a,A',R',b,B,T',f,sk,ig,zj,κd,JJ,ka,ma,ib,kf,w,_,proof⟩ :=
    (spec i p).mp (selected i p ip)
  have tuple : Rt_tuple_d w p := proof.1
  exact_pack ⟨k,g,j,d,J',a,A',R',b,B,T',f,sk,ig,zj,κd,JJ,ka,ma,ib,kf,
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
  obtain_dep ⟨D,W,A,S,dom,fs,ran,tr,inside,check⟩ := il_history_records_collect_l ZC hw diag linear hz empty root src
    κX JX kX theory uniform steps (fun i k a Y R iα sk => count k a Y R
      (diag.order.ordinal.transitive i iα k sk.predecessor_mem)) prod ops codes
  obtain_dep ⟨a,da⟩ := ZF.exists_inclusionInjection Z I (fun i id => ((dom i).mp id).1)
  obtain_dep ⟨b,ab⟩ := sizeα
  have countW := ZF.ordinal_image_bound_l I Z (hw.isOrdinal kp)
    (ZF.exists_compositionInjection Z I da ab) fs
    (fun p pW => ((ran p).mp pW).imp fun _ e => ⟨fs.input_mem_of_pairMember e,e⟩)
  exact_pack ⟨D,W,A,S,dom,fs,ran,countW,tr,inside,check⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_RelationHistoryRecords

section _merged_1_RelationHistoryRecordCheck
/-! # 同一原迭代图上全部后继的有界检验 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (kp : M.Models KP) in
set_predicate Il_history_record0_d / il_history_record0_m (S ω L C Q G z κ J H i p) in M using kp, kp.1 :=
  ⟪∃ k ∈ i, ∃ g ∈ S, ∃ j ∈ S, ∃ d ∈ S, ∃ I₀ ∈ S, ∃ a ∈ S, ∃ X ∈ S,
    ∃ R ∈ S, ∃ b ∈ S, ∃ Y ∈ S, ∃ T ∈ S, ∃ f ∈ S,
    KP.succ0_sat_l(i,k) ∧ rd_entry0_sat_l(i,g,H) ∧ It_map0_d(G,z,k,j) ∧
    rd_entry0_sat_l(κ,d,j) ∧ rd_entry0_sat_l(J,I₀,j) ∧
    rd_entry0_sat_l(k,a,Q) ∧ Smdl0_d(a,X,R) ∧ rd_entry0_sat_l(i,b,Q) ∧
    It_map0_d(G,k,i,f) ∧ Il_succ_record0_d(S,p,ω,L,C,X,R,d,I₀,g,b,Y,T,f)⟫

theorem il_history_record0_delta_l {n} (S ω L C Q G z κ J H i p : Term n) :
    (il_history_record0_m S ω L C Q G z κ J H i p).IsDelta0 := by
  iterate 12 apply Formula.IsDelta0.existsMem
  exact .conj (KP.succ0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.conj (it_map0_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..)
    (.conj (smdl0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.conj (it_map0_delta_l ..)
      (il_succ_record0_delta_l ..)))))))))

variable (kp : M.Models KP) in
set_predicate Il_history_successors0_d / il_history_successors0_m
    (S ω L C α Q G z κ J H D W A) in M using kp, kp.1 :=
  ⟪D ⊆ α ∧ (∀ i ∈ α, i ∈ D ↔ ∃ k ∈ i, KP.succ0_sat_l(i,k)) ∧ Fn0_d(D,W,A) ∧ W ⊆ S ∧
    ∀ i ∈ D, ∀ p ∈ W, rd_entry0_sat_l(i,p,A) → Il_history_record0_d(S,ω,L,C,Q,G,z,κ,J,H,i,p)⟫

theorem il_history_successors0_delta_l {n} (S ω L C α Q G z κ J H D W A : Term n) :
    (il_history_successors0_m S ω L C α Q G z κ J H D W A).IsDelta0 :=
  .conj (.atom _ _ _) (.conj (.forallMem _ (.iff (.mem _ _) (.existsMem _ (KP.succ0_delta_l ..))))
    (.conj (fn0_delta_l ..) (.conj (.atom _ _ _) (.forallMem _ (.forallMem _
      (.imp (rd_entry0_delta_l ..) (il_history_record0_delta_l ..)))))))

theorem Il_history_record_d.bounded_l (kp : M.Models KP) {S U ω L C Q G z κ J H i p : M.Domain}
    (tr : M.TransitiveSet S) (QS : M.mem Q S) (GS : M.mem G S) (HS : M.mem H S) (pS : M.mem p S)
    (h : Il_history_record_d kp U ω L C Q G z κ J H i p) :
    Il_history_record0_d kp S ω L C Q G z κ J H i p := by
  obtain_dep ⟨k,g,j,d,J',a,X,R,b,Y,T,f,sk,ig,zj,κd,JJ,ka,ma,ib,kf,record⟩ := h
  have arr {k i f : M.Domain} (h : It_map_d G k i f) : M.mem f S := by
    obtain_dep ⟨r,_,rf⟩ := h
    exact (rd_entry_transitive_l tr GS rf).2
  have jS := arr zj
  have bS := (rd_entry_transitive_l tr QS ib).2
  have aS := (rd_entry_transitive_l tr QS ka).2
  have fields {p a b : M.Domain} (hp : M.mem p S) (h : KPair_d M p a b) : M.mem a S ∧ M.mem b S := by
    have pull x (hx : x = a ∨ x = b) := (kpair_union_l M h x).mpr hx
    obtain_dep ⟨u,up,au⟩ := pull a (.inl rfl)
    obtain_dep ⟨v,vp,bv⟩ := pull b (.inr rfl)
    exact ⟨tr u (tr p hp u up) a au,tr v (tr p hp v vp) b bv⟩
  obtain_dep ⟨xS,rS⟩ := fields aS ma.1
  obtain_dep ⟨yS,tS⟩ := fields bS record.target_l.1
  obtain_dep ⟨w,_,row⟩ := record
  exact_pack ⟨k,sk.predecessor_mem,g,(rd_entry_transitive_l tr HS ig).2,j,jS,
    d,(rd_entry_transitive_l tr jS κd).2,J',(rd_entry_transitive_l tr jS JJ).2,
    a,aS,X,xS,R,rS,b,bS,Y,yS,T,tS,f,arr kf,sk,ig,it_map0_iff_l.mpr zj,κd,JJ,ka,ma,ib,
    it_map0_iff_l.mpr kf,w,Rt_tuple_d.members_l (k := 19) (v := w) row.1 tr pS,row⟩

variable (ZC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l ZC
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l ZC)
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))

/-- 对原图的后继档案一起施加有界检验。归入同一支撑的都是原资料及实际选出的档案。 -/
theorem il_history_successors0_l {ω L C P α T Q G z c X R κ J H : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T Q G)
    (linear : ∀ k i, M.mem i α → M.mem k i → Rd_entry_d k i T)
    (hz : M.mem z α) (empty : ∀ x, ¬ M.mem x z)
    (root : Rd_entry_d z c Q) (src : Smdl_d I c X R) (κX : M.mem κ X) (JX : M.mem J X)
    (kX : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (theory : Sc_theory_d I ω X R) (uniform : Sc_uniform_d I ω X R κ)
    (steps : Il_input_successors_d Z ω α Q G z κ J H) (limits : Il_input_limits_d Z α Q G)
    (sizeα : M.CardinalLessOrEqual I α ω) (sizeX : M.CardinalLessOrEqual I X ω)
    (prod : M.IsCartesianProduct I P ω ω) (ops : M.IsCartesianProduct I L ω P) (codes : Scode_d I ω C) :
    ∃ D W A, M.IsRangeOf I W A ∧ M.CardinalLessOrEqual I W ω ∧
      ∀ S, M.TransitiveSet S → M.mem Q S → M.mem G S → M.mem H S → M.MemberSubset W S →
        Il_history_successors0_d kp S ω L C α Q G z κ J H D W A := by
  obtain_dep ⟨D,W,A,U,dom,fn,ran,size,_,_,row⟩ := il_history_records_l ZC hw diag linear hz empty root src
    κX JX kX theory uniform steps limits sizeα sizeX prod ops codes
  refine_pack ⟨D,W,A,ran,size,fun S tr qS gS hS wS => ?_⟩
  exact ⟨fun i hi => ((dom i).mp hi).1,
    fun i hi => ⟨fun h => ((dom i).mp h).2.imp fun _ s => ⟨s.predecessor_mem,s⟩,
      fun ⟨k,_,s⟩ => (dom i).mpr ⟨hi,k,s⟩⟩,
    fn0_of_function_l kp fn,wS,fun i _ p hp ip => Il_history_record_d.bounded_l kp tr qS gS hS
      (wS p hp) (row i p ip)⟩

variable (Z₀ : M.Models ZF)
local_alias "K₀" => ZF.modelsKP Z₀
local_alias "I₀" => kp_pair_l (ZF.modelsKP Z₀)

/-- 有界检验通过的档案恢复同一原迭代图的后继律。源和末行由原模型表唯一确定，
    根箭头和后继箭头由原过渡表唯一确定，故恢复的是指定后继。 -/
theorem Il_history_successors0_d.read_l {S ω L C P α T Q G z κ J H D W A c X R : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I₀ ω α T Q G)
    (root : Rd_entry_d z c Q) (src : Smdl_d I₀ c X R)
    (kX : (smdl_structure_l I₀ (R := R) src.2.1).Models KP)
    (fn : M.IsSetFunction I₀ H) (prod : M.IsCartesianProduct I₀ P ω ω)
    (ops : M.IsCartesianProduct I₀ L ω P) (codes : Scode_d I₀ ω C)
    (h : Il_history_successors0_d K₀ S ω L C α Q G z κ J H D W A) :
    Il_input_successors_d Z₀ ω α Q G z κ J H := by
  obtain_dep ⟨_,dom,sel,_,rows⟩ := h
  refine ⟨fn,fun i k iα s => ?_⟩
  have iD := (dom i iα).mpr ⟨k,s.predecessor_mem,s⟩
  obtain_dep ⟨p,pW,ip⟩ := sel.2.1 i iD
  obtain_dep ⟨k',_,g,_,j,_,d,_,J',_,a,_,A',_,R',_,b,_,B',_,T',_,f,_,s',ig,zj,κd,JJ,ka,ma,ib,kf,row⟩ :=
    rows i iD p pW ip
  have eq := Structure.SuccessorOf.predecessor_eq Z₀.1 ((diag.order.ordinal.mem iα).mem s.predecessor_mem) s s'
  subst k'
  have sj := it_map0_iff_l.mp zj
  have sf := it_map0_iff_l.mp kf
  have ma' := (smdl0_iff_l K₀).mp ma
  have mb' := (smdl0_iff_l K₀).mp row.target_l
  have mp := diag.elementary z k j c X R a A' R' sj root ka src ma'
  have kA := mp.native_models_l Z₀ hw src ma' kX
  refine ⟨g,ig,fun j₀ d₀ J₀ a₀ A₀ R₀ b₀ B₀ T₀ f₀ zj₀ κd₀ JJ₀ ka₀ ma₀ ib₀ mb₀ kf₀ => ?_⟩
  have ej := diag.map_unique_l Z₀ zj₀ sj
  have ef := diag.map_unique_l Z₀ kf₀ sf
  have ea := diag.model_function.2 k a₀ a ka₀ ka
  have eb := diag.model_function.2 i b₀ b ib₀ ib
  subst j₀ f₀ a₀ b₀
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I₀ ma₀ ma'
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I₀ mb₀ mb'
  have ed := mp.1.1.1.2 κ d₀ d κd₀ κd
  have eJ := mp.1.1.1.2 J J₀ J' JJ₀ JJ
  subst d₀ J₀
  exact row.read_l Z₀ hw ma' kA.1 prod ops codes

end YesMetaZFC.SetTheory.Pmax
end _merged_1_RelationHistoryRecordCheck
