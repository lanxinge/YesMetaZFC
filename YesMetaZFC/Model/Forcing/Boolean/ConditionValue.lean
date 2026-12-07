import YesMetaZFC.Model.Forcing.Boolean.RegularAlgebra
import YesMetaZFC.Model.Forcing.Ground.Collapse
import YesMetaZFC.SetTheory.Boolean.ProjectionKernel
import YesMetaZFC.Model.Forcing.Extension.Generic

section _merged_0_NameMap
/-! # 任意实际名字在同一内部完备化中的成员真值图

先构造整张原模型内函数图，再对每个接受基点的实际泛型读出它。
该接口保留全部规范名称对应；不把可能有核的真值图冒充完全嵌入。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

theorem bv_name_map_l {B R z : M.Domain} (O : Cond_order_d M B R z) (b τ Q : M.Domain) :
    ∃ K S e F, (∀ V, M.mem V K ↔ Ropen_d B R z V) ∧ (∀ p, ¬ M.mem p e) ∧
      (∀ U V, Entry_d M U V S ↔ M.mem U K ∧ M.mem V K ∧ M.MemberSubset U V) ∧
      BooleanZF.Cba_d I K S e ∧
      M.IsSetFunctionFromTo I F Q K ∧
      (∀ q V, Entry_d M q V F ↔ M.mem q Q ∧ Bv_mem_d B R z b τ q V) ∧
      ∀ G, Generic_d M B R z G → G b → ∀ H : (extension_l M hZF B R z G).Domain,
        Qval_d M B R z G τ H → ∃ j : M.Domain → (extension_l M hZF B R z G).Domain,
          Function.Injective j ∧ (∀ a y, (extension_l M hZF B R z G).mem y (j a) ↔ ∃ c, M.mem c a ∧ j c = y) ∧
          (∀ a t, Check_d M b a t → Qval_d M B R z G t (j a)) ∧
          ∀ q V, Entry_d M q V F →
            ((∃ p, G p ∧ M.mem p V) ↔ (extension_l M hZF B R z G).mem (j q) H) := by
  obtain_dep ⟨K,S,e,family,empty,order,algebra⟩ := ropen_completion_l hZF O
  obtain_dep ⟨P,F,_,fn,values⟩ := bv_mem_graph_l hZF B R z b τ Q
  have typed : M.IsSetFunctionFromTo I F Q K := ⟨fn.1,fn.2.1,fun q hq => by
    obtain_dep ⟨V,_,qV⟩ := fn.2.2 q hq
    have value := ((values q V).mp qV).2
    exact ⟨V,(family V).mpr ⟨fun p hp => ⟨((value p).mp hp).1,((value p).mp hp).2.1⟩,
      value.regular_l hZF O⟩,qV⟩⟩
  refine_pack ⟨K,S,e,F,family,empty,order,algebra,typed,values,?_⟩
  intro G generic hb H valueH
  obtain_dep ⟨j,checks,full,inj⟩ := check_map_l O hZF generic hb
  refine ⟨j,inj,full,checks,?_⟩
  intro q V qV
  obtain_dep ⟨a,check,_,_⟩ := zf_check_l M hZF (generic.proper b hb).1 q
  exact (((values q V).mp qV).2).value_l hZF O generic check (checks q a check) valueH

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_NameMap

section _merged_1_NameLocalization
/-! # 实际条件下的名字真值局部化与核处理

条件 p 的主正则开集 U 自动构造。相交到 U 的完全同态具有核上确界 ¬U，
通用核定理实际给出其忠实限制；名字图沿该同态复合后，在包含 p 的每个
原泛型中保留原来的成员读取。未在这里预设名字图本身是完全同态。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))
include hZF

theorem ropen_condition_l {B R z p : M.Domain} (O : Cond_order_d M B R z) (hp : M.mem p B) (hz : p ≠ z) :
    ∃ U, Ropen_d B R z U ∧ M.mem p U ∧
      ∀ V, Ropen_d B R z V → M.mem p V → M.MemberSubset U V := by
  let ρ : Env M 4 := ⟨fun i => [B,R,z,p].get i,fun _ => B⟩
  let φ : UnarySchema 4 := { code := closedₛ below_m (.bound 1) (.bound 2) (.bound 3) .newest (.bound 4) }
  obtain_dep ⟨D,members⟩ := ZF.separation_exists_d hZF φ ρ B
  have read q : M.mem q D ↔ Below_d M B R z q p :=
    ((members q).trans (and_congr_right fun _ => readₛ below_sat_l M hZF.1 ..)).trans
      ⟨And.right,fun h => ⟨h.1,h⟩⟩
  have lower : Lower_d M B R z (fun q => M.mem q D) :=
    fun r q _ hq hr => (read q).mpr (below_trans_l O hp hq ((read r).mp hr))
  obtain_dep ⟨U,regular,values⟩ := ropen_closure_l hZF O D
  refine ⟨U,regular,(values p).mpr ⟨hp,hz,dense_intro_l O lower hp ((read p).mpr (below_refl_l O hp hz))⟩,?_⟩
  intro V valid hV q hq
  obtain_dep ⟨hq,hz,dense⟩ := (values q).mp hq
  apply valid.2.2 q hq hz
  intro r hr
  obtain_dep ⟨s,hs,hD⟩ := dense r hr
  exact ⟨s,hs,valid.2.1 p s hp ((read s).mp hD) hV⟩

theorem bv_local_kernel_l {B R z p : M.Domain} (O : Cond_order_d M B R z)
    (hp : M.mem p B) (hz : p ≠ z) (b τ Q : M.Domain) :
    ∃ K S e U A P N k J F,
      (∀ V, M.mem V K ↔ Ropen_d B R z V) ∧ (∀ r, ¬ M.mem r e) ∧
      (∀ V W, Entry_d M V W S ↔ M.mem V K ∧ M.mem W K ∧ M.MemberSubset V W) ∧
      BooleanZF.Cba_d I K S e ∧ M.mem p U ∧
      (∀ V, Ropen_d B R z V → M.mem p V → M.MemberSubset U V) ∧
      BooleanZF.Bi_d I K S U A ∧ BooleanZF.Cba_d I A S e ∧ BooleanZF.Cbh_d I K S e A S e P ∧
      (∀ V, M.mem V N ↔ M.mem V K ∧ Entry_d M V e P) ∧ BooleanZF.Bsup_d I K S N k ∧
      BooleanZF.Imp_d I K S U e k ∧
      (∀ V, M.mem V K → (Entry_d M V e P ↔ Entry_d M V k S)) ∧
      M.IsRestrictionOf I J P A ∧ BooleanZF.Cbh_d I A S e A S e J ∧ M.IsSetBijectionFromTo I J A A ∧
      M.IsSetFunctionFromTo I F Q A ∧
      (∀ q V, Entry_d M q V F ↔ M.mem q Q ∧ ∃ W, Bv_mem_d B R z b τ q W ∧ BooleanZF.Meet_d I K S W U V) ∧
      ∀ G, Generic_d M B R z G → G b → G p → ∀ H : (extension_l M hZF B R z G).Domain,
        Qval_d M B R z G τ H → ∃ j : M.Domain → (extension_l M hZF B R z G).Domain,
          Function.Injective j ∧ (∀ a y, (extension_l M hZF B R z G).mem y (j a) ↔ ∃ c, M.mem c a ∧ j c = y) ∧
          (∀ a t, Check_d M b a t → Qval_d M B R z G t (j a)) ∧
          ∀ q V, Entry_d M q V F → ((∃ r, G r ∧ M.mem r V) ↔ (extension_l M hZF B R z G).mem (j q) H) := by
  obtain_dep ⟨K,S,e,F₀,family,empty,order,algebra,fn₀,values₀,read₀⟩ := bv_name_map_l hZF O b τ Q
  obtain_dep ⟨U,regular,pU,minimal⟩ := ropen_condition_l hZF O hp hz
  have hU := (family U).mpr regular
  obtain_dep ⟨A,P,N,k,J,interval,localAlgebra,project,projectValues,kernel,sup,complement,principal,restriction,reduced,bij⟩ :=
    algebra.project_kernel_l I hZF hU
  obtain_dep ⟨F,fn,compose⟩ := ZF.exists_compositionFunction hZF I fn₀ project.function
  have graph q V : Entry_d M q V F ↔ M.mem q Q ∧ ∃ W,
      Bv_mem_d B R z b τ q W ∧ BooleanZF.Meet_d I K S W U V := by
    apply (compose q V).trans
    refine and_congr_right fun hq => ?_
    constructor
    · rintro ⟨W,qW,WV⟩
      exact ⟨W,((values₀ q W).mp qW).2,((projectValues W V).mp WV).2⟩
    · rintro ⟨W,value,meet⟩
      have qW := (values₀ q W).mpr ⟨hq,value⟩
      exact ⟨W,qW,(projectValues W V).mpr ⟨fn₀.output_mem_of_pairMember qW,meet⟩⟩
  refine_pack ⟨K,S,e,U,A,P,N,k,J,F,family,empty,order,algebra,pU,minimal,interval,localAlgebra,project,
    kernel,sup,complement,principal,restriction,reduced,bij,fn,graph,?_⟩
  intro G generic hb hpG H valueH
  obtain_dep ⟨j,inj,full,checks,reads⟩ := read₀ G generic hb H valueH
  refine ⟨j,inj,full,checks,?_⟩
  intro q V qV
  obtain_dep ⟨_,W,qW,WV⟩ := (compose q V).mp qV
  have hW := fn₀.output_mem_of_pairMember qW
  have meet := ropen_meet_values_l hZF family order algebra.toBoolean_d hW hU ((projectValues W V).mp WV).2
  apply Iff.trans ?_ (reads q W qW)
  constructor
  · rintro ⟨r,hr,hV⟩
    exact ⟨r,hr,((meet r).mp hV).1⟩
  · rintro ⟨r,hr,hrW⟩
    obtain_dep ⟨s,hs,sr,sp⟩ := generic.directed r p hr hpG
    have proper := generic.proper s hs
    exact ⟨s,hs,(meet s).mpr ⟨((family W).mp hW).2.1 r s (generic.proper r hr).1 ⟨proper.1,proper.2,sr⟩ hrW,
      regular.2.1 p s hp ⟨proper.1,proper.2,sp⟩ pU⟩⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_NameLocalization

section _merged_2_ConditionValue
/-! # 主正则开集的泛型读取与可数反射中的序判据 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF) {B R z : M.Domain} (O : Cond_order_d M B R z)
include hZF O

theorem ropen_condition_hit_l {p C : M.Domain} (hp : M.mem p B) (hz : p ≠ z)
    (pC : M.mem p C) (minimal : ∀ V, Ropen_d B R z V → M.mem p V → M.MemberSubset C V)
    {G : M.Domain → Prop} (generic : Generic_d M B R z G) :
    (∃ q, G q ∧ M.mem q C) ↔ G p := by
  let ρ : Env M 4 := ⟨fun i => [B,R,z,p].get i,fun _ => B⟩
  let φ : UnarySchema 4 := { code := closedₛ below_m (.bound 1) (.bound 2) (.bound 3) .newest (.bound 4) }
  obtain_dep ⟨D,members⟩ := ZF.separation_exists_d hZF φ ρ B
  have read q : M.mem q D ↔ Below_d M B R z q p :=
    ((members q).trans (and_congr_right fun _ => readₛ below_sat_l M hZF.1 ..)).trans ⟨And.right,fun h => ⟨h.1,h⟩⟩
  obtain_dep ⟨V,regular,values⟩ := ropen_closure_l hZF O D
  have pV := (values p).mpr ⟨hp,hz,fun q hq => ⟨q,below_refl_l O hq.1 hq.2.1,(read q).mpr hq⟩⟩
  constructor
  · rintro ⟨q,hq,qC⟩
    obtain_dep ⟨r,hr,rD⟩ := generic.meets q hq D ((values q).mp (minimal V regular pV q qC)).2.2
    exact generic.upward r p hr hp ((read r).mp rD).2.2
  · exact fun h => ⟨p,h,pC⟩

omit hZF O in
theorem ropen_hit_inter_l {A C V : M.Domain} (left : Ropen_d B R z A) (right : Ropen_d B R z C)
    (inter : ∀ p, M.mem p V ↔ M.mem p A ∧ M.mem p C)
    {G : M.Domain → Prop} (generic : Generic_d M B R z G) :
    (∃ p, G p ∧ M.mem p V) ↔ (∃ p, G p ∧ M.mem p A) ∧ ∃ p, G p ∧ M.mem p C := by
  constructor
  · rintro ⟨p,hp,hV⟩
    exact ⟨⟨p,hp,((inter p).mp hV).1⟩,p,hp,((inter p).mp hV).2⟩
  · rintro ⟨⟨p,hp,pa⟩,q,hq,qc⟩
    obtain_dep ⟨r,hr,rp,rq⟩ := generic.directed p q hp hq
    have pos := generic.proper r hr
    exact ⟨r,hr,(inter r).mpr ⟨left.2.1 p r (generic.proper p hp).1 ⟨pos.1,pos.2,rp⟩ pa,
      right.2.1 q r (generic.proper q hq).1 ⟨pos.1,pos.2,rq⟩ qc⟩⟩

theorem ropen_countable_le_l (f : Nat → M.Domain) (onto : Function.Surjective f) {p C X Y : M.Domain}
    (hp : M.mem p B) (hz : p ≠ z) (pC : M.mem p C)
    (minimal : ∀ V, Ropen_d B R z V → M.mem p V → M.MemberSubset C V)
    (left : Ropen_d B R z X) (right : Ropen_d B R z Y) (sub : M.MemberSubset X C)
    (test : ∀ G, Generic_d M B R z G → G p → (∃ q, G q ∧ M.mem q X) → ∃ q, G q ∧ M.mem q Y) :
    M.MemberSubset X Y := by
  intro x hx
  apply Classical.byContradiction
  intro hn
  obtain_dep ⟨q,hq,neg⟩ := regular_neg_witness_l right.2 (left.1 x hx).1 (left.1 x hx).2 hn
  obtain_dep ⟨G,generic,qG⟩ := internal_generic_l O f onto hq.1 hq.2.1
  have qX := left.2.1 x q (left.1 x hx).1 hq hx
  have pG := (ropen_condition_hit_l hZF O hp hz pC minimal generic).mp ⟨q,qG,sub q qX⟩
  obtain_dep ⟨r,rG,rY⟩ := test G generic pG ⟨q,qG,qX⟩
  obtain_dep ⟨s,sG,sq,sr⟩ := generic.directed q r qG rG
  have pos := generic.proper s sG
  exact neg s ⟨pos.1,pos.2,sq⟩ (right.2.1 r s (generic.proper r rG).1 ⟨pos.1,pos.2,sr⟩ rY)

end YesMetaZFC.Model.Forcing.Internal
end _merged_2_ConditionValue
