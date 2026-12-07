import YesMetaZFC.SetTheory.Pmax.Closure.NativeTerminal

/-! # 末端普通历史与新条件的相对构造参数 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal Ideal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K
local notation "W[" src "," R₀ "]" => smdl_structure_l I (R := R₀) (And.left (And.right (And.left src)))

/-- 从同一末端档案读出真实根腿。新参数沿这条腿运输原见证实数，再由包含上传到工作条件。 -/
theorem Cl_native_terminal_d.history_parameter_l {ω Ω z q : M.Domain} {P : Co_pmax_condition_d Z ω Ω z q}
    {ω₀ z₀ E F T Qs Gs H As L U C D B b A N J V : W[P.src,P.R].Domain}
    (h : Cl_native_terminal_d CM P ω₀ z₀ E F T Qs Gs H As L U C D B b A N J V)
    (wω : ω₀.val = ω) (zz : z₀.val = z) (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (chain : M.IsSetFunction I E.val) {i p : M.Domain} (iw : M.mem i ω) (ip : Rd_entry_d i p E.val)
    (Q : Co_pmax_condition_d Z ω Ω z p) :
    ∃ Y L, ∃ v : Fin 19 → M.Domain, Rd_entry_d i Y N.val ∧ Rd_entry_d i L J.val ∧
      Cl_limit_record_d ω z P.k.val b.val p v ∧ (∀ j, M.mem (v j) P.D) ∧ v 12 = Y ∧ v 15 = L ∧
      (∀ B, Co_ns_trace0_d L Y B → Co_strength_history_d Z ω z Q.c Q.k.val Q.J.val Q.a.val P.D B b.val) ∧
      ∃ x, Co_parameter_witness_d P.kpD P.w P.k b x := by
  have core : Cl_row_core_d CM ω Ω z P.k.val b.val E.val A.val N.val J.val V.val := by
    simpa only [wω,zz] using h.core
  obtain_dep ⟨Y,iY⟩ := (core.models.2 i).mp iw
  obtain_dep ⟨L,iL⟩ := (core.ideals.2 i).mp iw
  obtain_dep ⟨p',_,r,v,ip',ir,tag,record,vY,vL⟩ := core.row i Y L iY iL
  have eq := chain.2 i p' p ip' ip
  subst p'
  have own n := Rt_tuple_d.members_l tag P.transitive (rd_entry_transitive_l P.transitive A.property ir).2 n
  obtain_dep ⟨_,root⟩ := Q.row_l Z wf hw
  obtain_dep ⟨hist,len,tip,tr,last,j,crit,ab,ij,_⟩ := cl_limit_record_read_l Z hw Q root record
  refine_pack ⟨Y,L,v,iY,iL,record,own,vY,vL,fun B trace => ⟨v 1,v 2,v 3,v 4,v 5,P.k.val,v 11,v 12,v 13,v 14,v 15,len,hist.diagram,
    hist.linear,hist.first,hist.steps,hist.limits,tip,tr,last,j,own 14,own 12,ab,ij,vY.symm ▸ vL.symm ▸ trace⟩,?_⟩
  have em := hist.diagram.elementary z P.k.val (v 14) Q.c Q.D Q.R (v 11) (v 12) (v 13)
    j hist.first tip Q.src.1 last.1
  obtain_dep ⟨x,param⟩ := Q.parameter
  have wQ : M.mem ω Q.D := by simpa only [Q.omega_eq] using Q.w.property
  have wEq : (⟨ω,wQ⟩ : W[Q.src,Q.R].Domain) = Q.w := Subtype.ext Q.omega_eq.symm
  have kEq : (⟨Q.k.val,em.1.1.input_mem_of_pairMember crit⟩ : W[Q.src,Q.R].Domain) = Q.k := Subtype.ext rfl
  have aEq : (⟨Q.a.val,em.1.1.input_mem_of_pairMember ab⟩ : W[Q.src,Q.R].Domain) = Q.a := Subtype.ext rfl
  have par : Co_parameter_witness_d Q.kpD ⟨ω,wQ⟩
      ⟨Q.k.val,em.1.1.input_mem_of_pairMember crit⟩ ⟨Q.a.val,em.1.1.input_mem_of_pairMember ab⟩ x := by
    simpa only [wEq,kEq,aEq] using param
  obtain_dep ⟨hx,up⟩ := co_parameter_stage_l Z hw wQ x.property Q.transitive tr P.transitive
    Q.src last P.src Q.kpD P.kpD em crit ab (own 12) par
  have wp : M.mem ω P.D := by simpa only [P.omega_eq] using P.w.property
  let W := W[P.src,P.R]
  let w : W.Domain := ⟨ω,wp⟩
  have pw : w = P.w := Subtype.ext P.omega_eq.symm
  have ht : W.IsHartogsNumber (kp_pair_l P.kpD) P.k w := pw.symm ▸ P.height
  have out : Co_parameter_witness_d P.kpD w P.k b ⟨x.val,hx⟩ := up ht
  exact ⟨⟨x.val,hx⟩,pw ▸ out⟩

/-- 末端参数满足原条件的相对构造条款，可以用同一载体及同一理想生成新的条件码。 -/
theorem Cl_native_terminal_d.condition_l {ω Ω z q : M.Domain} {P : Co_pmax_condition_d Z ω Ω z q}
    {ω₀ z₀ E F T Qs Gs H As L U C D B b A N J V : W[P.src,P.R].Domain}
    (h : Cl_native_terminal_d CM P ω₀ z₀ E F T Qs Gs H As L U C D B b A N J V)
    (wω : ω₀.val = ω) (zz : z₀.val = z) (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (chain : M.IsSetFunction I E.val) (domain : M.IsDomainOf I ω E.val)
    (roots : ∀ i p, Rd_entry_d i p E.val → Nonempty (Co_pmax_condition_d Z ω Ω z p)) :
    ∃ q', ∃ P' : Co_pmax_condition_d Z ω Ω z q',
      P'.D = P.D ∧ P'.k.val = P.k.val ∧ P'.J.val = P.J.val ∧ P'.a.val = b.val := by
  obtain_dep ⟨i,_,iw⟩ := hw.1.1
  obtain_dep ⟨p,ip⟩ := (domain i).mp iw
  obtain ⟨Q⟩ := roots i p ip
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,x,par⟩ := h.history_parameter_l CM wω zz wf hw chain iw ip Q
  obtain_dep ⟨q',code⟩ := rt_tuple_exists_l K (fun i : Fin 3 => [P.D,P.J.val,b.val].get i)
  let P' : Co_pmax_condition_d Z ω Ω z q' :=
    { P with a := b, parameter := ⟨x,par⟩, code := code }
  exact_pack ⟨q',P',rfl,rfl,rfl,rfl⟩

end YesMetaZFC.SetTheory.Pmax
