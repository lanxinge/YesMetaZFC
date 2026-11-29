import YesMetaZFC.Model.SetTheory.Embedding.FiniteTruthCheck
import YesMetaZFC.Model.SetTheory.Embedding.FiniteAssignmentCheck
import YesMetaZFC.SetTheory.Card.FiniteSequenceRecursion
import YesMetaZFC.SetTheory.CumulativeClosure

/-! # 用两张总真值表核验原初等箭头 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

set_predicate Sft_test_d / sft_test_m (b n F X Y j J K C T U) in M :=
  ⟪∀ r ∈ n, ∀ f ∈ J, ∀ g ∈ K, Fn0_d(b,X,f) → Cp0_d(b,X,Y,f,j,g) →
    (Sft_at_d(C,T,F,r,f) ↔ Sft_at_d(C,U,F,r,g))⟫

theorem sft_test_delta_l {m} (b n F X Y j J K C T U : Term m) :
    (sft_test_m b n F X Y j J K C T U).IsDelta0 :=
  .forallMem _ (.forallMem _ (.forallMem _ (.imp (fn0_delta_l ..) (.imp (cp0_delta_l ..)
    (.iff (sft_at_delta_l ..) (sft_at_delta_l ..))))))

variable (kp : M.Models KP) in
set_predicate Sft_arrow_d / sft_arrow_m (ω L C X R Y S j J K T U) in M using kp, kp.1 :=
  ⟪Sft_fseq_d(ω,X,J) ∧ Sft_fseq_d(ω,Y,K) ∧ Fn0_d(X,Y,j) ∧
    (∀ p ∈ T, ∃ a ∈ C, ∃ f ∈ J, kpair0_sat_l(p,a,f)) ∧
    (∀ p ∈ U, ∃ a ∈ C, ∃ g ∈ K, kpair0_sat_l(p,a,g)) ∧
    (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ Y, rd_entry0_sat_l(x,z,j) → rd_entry0_sat_l(y,z,j) →
      Formula.satisfies_extensionalEq_iff_eq(x,y)) ∧
    ∀ a ∈ C, ∀ p ∈ a, ∀ F ∈ p, ∀ b ∈ ω, ∀ n ∈ ω,
      Fb_program_d(ω,b,n,L,F) →
      Sft_chart_d(b,n,L,F,X,R,J,C,T) ∧ Sft_chart_d(b,n,L,F,Y,S,K,C,U) ∧
      Sft_test_d(b,n,F,X,Y,j,J,K,C,T,U)⟫

theorem sft_arrow_delta_l {m} (ω L C X R Y S j J K T U : Term m) :
    (sft_arrow_m ω L C X R Y S j J K T U).IsDelta0 := by
  refine .conj (sft_fseq_delta_l ..) (.conj (sft_fseq_delta_l ..) ?_)
  refine .conj (fn0_delta_l ..) (.conj (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
    (.conj (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))) ?_))
  exact .conj
    (.forallMem _ (.forallMem _ (.forallMem _
      (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.atom _ _ _))))))
    (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
      (.imp (fb_program_delta_l ..) (.conj (sft_chart_delta_l ..)
        (.conj (sft_chart_delta_l ..) (sft_test_delta_l ..)))))))))

variable (Z : M.Models ZF)
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 从给定的候选表和实际字母表恢复原初等图。 -/
theorem Sft_arrow_d.read_l {ω c d P L C X R Y S j J K T U : M.Domain} (hw : M.IsOmega ω)
    (prod : M.IsCartesianProduct I P ω ω) (ops : M.IsCartesianProduct I L ω P)
    (codes : Scode_d I ω C) (src : Smdl_d I c X R) (dst : Smdl_d I d Y S)
    (h : Sft_arrow_d kp ω L C X R Y S j J K T U) : Smap_d I ω c d X Y j := by
  obtain ⟨jt,kt,fn,_,_,inj,check⟩ := h
  apply (smap_finite_iff_l Z hw src dst).mpr
  have hJ := (sft_fseq_iff_l Z hw).mp jt
  have hK := (sft_fseq_iff_l Z hw).mp kt
  refine ⟨⟨fn0_function_l kp fn,fun x y z xz yz =>
    inj x (fn.bound_l xz).1 y (fn.bound_l yz).1 z (fn.bound_l xz).2 xz yz⟩,?_⟩
  intro b n F E D bw prog bnd hE hD r hr f g fe gd a
  have fl : M.IsSetFunctionFromTo I F n L := ⟨prog.2.1.2.1,prog.2.1.2.2,fun i hi => by
    obtain ⟨v,iv⟩ := (prog.2.1.2.2 i).mp hi
    exact ⟨v,sfm_node_mem_l I Z hw prod ops (hw.transitive kp n prog.1 i hi) (prog.2.2 i v iv),iv⟩⟩
  have p := fb_program_of_l kp prog bw bnd (fn0_of_function_l kp fl)
  obtain ⟨k,hk⟩ := (I).total F r
  have kc := (codes k).mpr ⟨n,F,r,hk,prog,hr⟩
  obtain ⟨q,qk,Fq⟩ := (kpair_union_l M hk F).mpr (.inl rfl)
  obtain ⟨t,u,cmp⟩ := check k kc q qk F Fq b bw n prog.1 p
  have ff := fn0_of_function_l kp ((hE f).mp fe)
  have gg := fn0_of_function_l kp ((hD g).mp gd)
  have fp := (hJ f).mpr ⟨b,bw,(hE f).mp fe⟩
  have gp := (hK g).mpr ⟨b,bw,(hD g).mp gd⟩
  have cp := (smf_assignment_l Z ff fn gg).mp a
  exact (sft_chart_truth_l Z hw p codes hJ t hE hr fe).symm.trans
    ((cmp r hr f fp g gp ff cp).trans (sft_chart_truth_l Z hw p codes hK u hD hr gd))

/-- 给定初等图，两张实际赋值真值表覆盖所有内部程序，无需给行载体预先编号。 -/
theorem smap_chart_exists_l {ω c d L C X R Y S j : M.Domain} (hw : M.IsOmega ω)
    (codes : Scode_d I ω C) (src : Smdl_d I c X R) (dst : Smdl_d I d Y S)
    (h : Smap_d I ω c d X Y j) : ∃ J K T U, Sft_arrow_d kp ω L C X R Y S j J K T U := by
  obtain ⟨inj,agree⟩ := (smap_finite_iff_l Z hw src dst).mp h
  obtain ⟨J,hJ⟩ := ZF.fseq_space_exists_l I Z hw X
  obtain ⟨K,hK⟩ := ZF.fseq_space_exists_l I Z hw Y
  obtain ⟨T,tBound,tRead⟩ := sft_table_l Z ω X R C J
  obtain ⟨U,uBound,uRead⟩ := sft_table_l Z ω Y S C K
  let fn := fn0_of_function_l kp inj.1
  refine ⟨J,K,T,U,(sft_fseq_iff_l Z hw).mpr hJ,(sft_fseq_iff_l Z hw).mpr hK,fn,tBound,uBound,
    fun x _ y _ z _ => inj.2 x y z,fun _ _ _ _ F _ b _ n _ p => ?_⟩
  refine ⟨sft_chart_l Z hw p codes hJ tRead,sft_chart_l Z hw p codes hK uRead,?_⟩
  obtain ⟨prog,bnd⟩ := p.read_l Z hw
  obtain ⟨E,hE⟩ := ZF.exists_functionSpace Z I b X
  obtain ⟨D,hD⟩ := ZF.exists_functionSpace Z I b Y
  intro r hr f _ g _ hf cp
  have fe := (hE f).mpr (fn0_function_l kp hf)
  have gd := (hD g).mpr (fn0_function_l kp cp.1)
  have a := (smf_assignment_l Z hf fn cp.1).mpr cp
  exact (sft_at_truth_l Z codes hJ tRead prog p.1 bnd hE hr fe).trans
    ((agree p.1 prog bnd hE hD r hr f g fe gd a).trans
      (sft_at_truth_l Z codes hK uRead prog p.1 bnd hD hr gd).symm)

/-- 行载体可数时，同一真值档案的赋值域及真值关系均可数。 -/
theorem smap_chart_iff_l {ω c d P L C X R Y S j : M.Domain} (hw : M.IsOmega ω)
    (prod : M.IsCartesianProduct I P ω ω) (ops : M.IsCartesianProduct I L ω P)
    (codes : Scode_d I ω C) (src : Smdl_d I c X R) (dst : Smdl_d I d Y S)
    (sizeX : M.CardinalLessOrEqual I X ω) (sizeY : M.CardinalLessOrEqual I Y ω) :
    Smap_d I ω c d X Y j ↔ ∃ J K T U,
      M.CardinalLessOrEqual I J ω ∧ M.CardinalLessOrEqual I K ω ∧
      M.CardinalLessOrEqual I T ω ∧ M.CardinalLessOrEqual I U ω ∧
      Sft_arrow_d kp ω L C X R Y S j J K T U := by
  constructor
  · intro h
    obtain ⟨J,K,T,U,hcert⟩ := smap_chart_exists_l Z hw (L := L) codes src dst h
    have jSmall := ZF.countable_fseq_l I Z hw sizeX ((sft_fseq_iff_l Z hw).mp hcert.1)
    have kSmall := ZF.countable_fseq_l I Z hw sizeY ((sft_fseq_iff_l Z hw).mp hcert.2.1)
    have small {J T : M.Domain} (size : M.CardinalLessOrEqual I J ω)
        (bound : ∀ p, M.mem p T → ∃ a, M.mem a C ∧ ∃ b, M.mem b J ∧ KPair_d M p a b) :
        M.CardinalLessOrEqual I T ω := by
      obtain ⟨D,prod⟩ := KP.kprod_exists_l kp C J
      obtain ⟨f,fi⟩ := ZF.countable_product_l I Z hw (scode_countable_l I Z hw codes) size prod
      obtain ⟨g,gi⟩ := ZF.exists_inclusionInjection Z I (fun p pT => (prod p).mpr (bound p pT))
      exact ZF.exists_compositionInjection Z I gi fi
    exact ⟨J,K,T,U,jSmall,kSmall,small jSmall hcert.2.2.2.1,small kSmall hcert.2.2.2.2.1,hcert⟩
  · rintro ⟨J,K,T,U,_,_,_,_,check⟩
    exact check.read_l Z hw prod ops codes src dst

/-- 完整赋值域及真值关系的实际秩由同一层中的原载体和程序码给出。 -/
theorem Sft_arrow_d.rank_l {ω L C X R Y S j J K T U ν V : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal ν) (rank : V_d I ν V) (wV : M.mem ω V) (cV : M.mem C V)
    (xV : M.mem X V) (yV : M.mem Y V) (h : Sft_arrow_d kp ω L C X R Y S j J K T U) :
    M.mem J V ∧ M.mem K V ∧ M.mem T V ∧ M.mem U V := by
  obtain ⟨js,ks,_,t,u,_,_⟩ := h
  have jV := ZF.v_fseq_mem_l I Z rank lim hw wV xV ((sft_fseq_iff_l Z hw).mp js)
  have kV := ZF.v_fseq_mem_l I Z rank lim hw wV yV ((sft_fseq_iff_l Z hw).mp ks)
  obtain ⟨A,AV,cA,jA⟩ := v_joint_bound_l I rank cV jV
  obtain ⟨B,BV,cB,kB⟩ := v_joint_bound_l I rank cV kV
  exact ⟨jV,kV,v_relation_mem_l I rank lim AV (fun p hp => by
    obtain ⟨a,aC,b,bJ,ab⟩ := t p hp
    exact ⟨a,cA a aC,b,jA b bJ,ab⟩),v_relation_mem_l I rank lim BV (fun p hp => by
    obtain ⟨a,aC,b,bK,ab⟩ := u p hp
    exact ⟨a,cB a aC,b,kB b bK,ab⟩)⟩

end YesMetaZFC.SetTheory.Internal
