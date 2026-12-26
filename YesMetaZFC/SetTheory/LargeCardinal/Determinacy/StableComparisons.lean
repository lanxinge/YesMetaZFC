import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.ScaleQueries
import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.Stabilization
open scoped YesMetaZFC.Tactic.Slim

/-! # 在稳定化坐标以上同时构造两张比较表 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private def tc_literal_m (p : Bool) : Formula 1 4 :=
  if p then .mem (.bound 3) (.bound 0) else .neg (.mem (.bound 3) (.bound 0))

/-- 相对模型的原谓词本身是最简单的双向查询。 -/
theoremₛ nm_literal_l {ω η m B A} (seq : Wd_sequence_d I ω η)
    (bound : M.IsSetFunctionFromTo I η ω m) (meas : Measurable_d I m)
    (reg : Rp_regular_d Z ω η B A) : Tc_low_d I ω η m B A := by
  obtain ⟨a,ha⟩ := lar_baire_ne_l Z reg.baire
  obtain ⟨S,seed⟩ := lar_tc_exists_l Z A B
  have hc (p : Bool) : (tc_literal_m p).FreeClosed := by cases p <;> closedₛ [tc_literal_m]
  refine nm_du_set_l CM reg.baire.1 seq bound meas reg hc ha reg.sub ?_
  intro x hx p
  let t : Fin 4 → M.Domain := Fin.cases A (Fin.cases B (Fin.cases a (fun _ => x)))
  let ρ : Env M 4 := ⟨t,fun _ => A⟩
  have hd : (tc_literal_m p).IsDelta0 := by cases p <;> first | exact .mem .. | exact .neg (.mem ..)
  have truth : Formula.satisfies ρ (tc_literal_m p) ↔ Jp_sign_d p x A := by
    cases p <;> simp only [tc_literal_m,Jp_sign_d,Bool.false_eq_true,ite_false,ite_true,
      Formula.satisfies_neg_iff,Formula.satisfies_mem_iff] <;> rfl
  constructor
  · rintro ⟨_,_,_,_,Q,_,tr,h⟩
    have inside i : M.mem (ρ.bound i) Q := by
      obtain ⟨_,ξ,hv,_⟩ := h
      exact (congrArg (fun v => M.mem v Q) (hv i)).mp (ξ.bound i).property
    exact truth.mp ((st_delta_l tr ⟨_,inside 0⟩ _ (hc p) hd ρ inside).mp h)
  · intro h
    have inside : ∀ i, M.mem (ρ.bound i) S := by
      rowₛ [seed.2.1,seed.2.2.1,seed.1 _ seed.2.2.1 _ ha,seed.1 _ seed.2.2.1 _ hx]
    exact ⟨Fin.cases ha (fun _ => hx),reg.sub,S,seed,S,la_seed_l S (ZF.models_kpi_l Z),seed.1,
      (st_delta_l seed.1 ⟨_,inside 0⟩ _ (hc p) hd ρ inside).mpr (truth.mpr h)⟩

/-- 仅指定一个首坐标和稳定化给出的另一坐标。再向上取三项，
分别供低塔、测度完备度和高塔使用。 -/
theoremₛ Tc_low_d.coded_scales_l (s : Nat → M.Domain) (onto : Function.Surjective s)
    {ω η m B X} (seq : Wd_sequence_d I ω η) (bound : M.IsSetFunctionFromTo I η ω m)
    (meas : Measurable_d I m) (base : Baire_d I ω B) (h : Tc_low_d I ω η m B X) :
    ∃ R S K K', Tc_each_d I ω η B R ∧ Tc_each_d I ω η B S ∧
      Mq_table_d CM ω B R K ∧ Mq_table_d CM ω B S K' ∧
      Ss_scale_d I true ω B X K ∧ Ss_scale_d I false ω B X K' := by
  have hw := base.1
  obtain ⟨o,empty,ow⟩ := hw.1.1
  obtain ⟨κ,_,ok⟩ := bound.2.2 _ ow
  obtain ⟨i,α,ia,stable⟩ := tc_stable_l CM base (seq.woodin _ _ ok) ok
  have iw := bound.input_mem_of_pairMember ia
  obtain ⟨j,sj,jw⟩ := hw.1.2 _ iw
  obtain ⟨k,sk,kw⟩ := hw.1.2 _ jw
  obtain ⟨l,sl,lw⟩ := hw.1.2 _ kw
  obtain ⟨δ,_,jd⟩ := bound.2.2 _ jw
  obtain ⟨β,_,kb⟩ := bound.2.2 _ kw
  obtain ⟨γ,_,lg⟩ := bound.2.2 _ lw
  have wd := seq.woodin _ _ jd
  have ad := seq.increasing _ _ _ _ sj.predecessor_mem ia jd
  have oj := Structure.IsOrdinal.empty_mem_of_nonempty (ZF.modelsKP Z)
    ((hw.isOrdinal (ZF.modelsKP Z)).mem jw) ⟨i,sj.predecessor_mem⟩ empty
  have kd := seq.increasing _ _ _ _ oj ok jd
  have db := seq.increasing _ _ _ _ sk.predecessor_mem jd kb
  obtain ⟨P,U,L,e,θ,C,J,Y,F,Q,D,T,S,W,W',K,K',tm,ms,pos,neg,rk,hk,sp,rk',hk',sn⟩ :=
    h.scales_l CM seq bound meas base lg kb sl.predecessor_mem
  obtain ⟨R,rt,tests⟩ := mq_table_l CM ms s onto meas tm base pos rk hk
  obtain ⟨R',rt',tests'⟩ := mq_table_l CM ms s onto meas tm base neg rk' hk'
  exact ⟨R,R',K,K',stable R rt.subset (tests _ _ wd db kd) (tests _ _ wd db ad),
    stable R' rt'.subset (tests' _ _ wd db kd) (tests' _ _ wd db ad),rt,rt',sp,sn⟩

end YesMetaZFC.SetTheory.LargeCardinal
