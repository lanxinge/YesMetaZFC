import YesMetaZFC.SetTheory.Pmax.Closure.NameRunSyntax
import YesMetaZFC.SetTheory.Pmax.Closure.StageColumnTables

/-! # 从同一份原生名称运行读取条件列和全正集枚举列 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (k : M.Models KP)
local notation "J" => kp_pair_l k

/-- 每个递归值使用的前段正是全图在当前指标处的实际限制。 -/
theorem cl_name_run_at_l {ρ : Env M 10} {F β i r : M.Domain}
    (run : M.IsRecursiveSequence J (cl_name_run_schema_l.denote ρ) F β) (ir : Rd_entry_d i r F) :
    ∃ G, M.IsRestrictionOf J G F i ∧ M.mem i (ρ.bound 1) ∧
      ∃ p e D U a κ T, KPair_d M r p e ∧ Kh_counted_d (ρ.bound 0) p ∧ Kh_counted_d (ρ.bound 0) e ∧
        Cl_name_coords_d (ρ.bound 0) p D U a κ ∧ M.mem i κ ∧ Cl_name_enum_d (ρ.bound 0) D κ U T e ∧
        Kh_truth_d (ρ.bound 3) (Kh_counted_d (ρ.bound 0)) co_name_stage_form_l
          (fun j => [ρ.bound 0,ρ.bound 2,ρ.bound 4,ρ.bound 5,p,p,ρ.bound 7].get j) ∧
        (i = ρ.bound 2 → p = ρ.bound 9) ∧
        (∀ j q h, Cl_name_read_d G j q h → p ≠ q ∧
          Kh_truth_d (ρ.bound 3) (Kh_counted_d (ρ.bound 0)) co_name_stage_form_l
            (fun j => [ρ.bound 0,ρ.bound 2,ρ.bound 4,ρ.bound 5,p,q,ρ.bound 7].get j)) ∧
        (∀ j, M.mem j i → M.SuccessorOf i j →
          Kh_truth_d (ρ.bound 3) (Kh_counted_d (ρ.bound 0)) co_name_stage_form_l
            (fun l => [ρ.bound 0,ρ.bound 2,ρ.bound 4,ρ.bound 5,p,j,ρ.bound 6].get l) ∨
          Kh_truth_d (ρ.bound 3) (Kh_counted_d (ρ.bound 0)) co_name_stage_form_l
            (fun l => [ρ.bound 0,ρ.bound 2,ρ.bound 4,ρ.bound 5,p,j,ρ.bound 2].get l)) ∧
        Cl_name_limit_law_d (ρ.bound 0) (ρ.bound 2) (ρ.bound 1) (ρ.bound 8) G i D U a κ := by
  have hi := (run.1.2.2 i).mpr ⟨r,ir⟩
  obtain ⟨G,cut,law⟩ := run.2 i hi r ir
  obtain ⟨j,jK,p,e,D,U,a,κ,T,dom,rest⟩ := (cl_name_run_schema_sat_l k ρ G r).mp law
  have same := k.1.eq_of_same_members j i fun t => (dom t).trans ((run.1.restriction hi cut).2.2 t).symm
  subst j
  exact ⟨G,cut,jK,p,e,D,U,a,κ,T,rest⟩

/-- 对实际运行前段投影两次，两个列的逐项配对值精确恢复原阶段。 -/
theorem cl_name_run_columns_l {ρ : Env M 10} {F β : M.Domain}
    (run : M.IsRecursiveSequence J (cl_name_run_schema_l.denote ρ) F β) :
    ∃ C E, M.IsSequenceOfLength J C β ∧ M.IsSequenceOfLength J E β ∧
      ∀ i p e, Cl_name_read_d F i p e ↔ Rd_entry_d i p C ∧ Rd_entry_d i e E := by
  obtain ⟨C,cf,cd,c⟩ := cl_pair_column_l k run.1.2.1 run.1.2.2 false
  obtain ⟨E,ef,ed,e⟩ := cl_pair_column_l k run.1.2.1 run.1.2.2 true
  refine ⟨C,E,⟨run.1.1,cf,cd⟩,⟨run.1.1,ef,ed⟩,fun i p a => ⟨?_,?_⟩⟩
  · rintro ⟨r,ir,tag⟩
    exact ⟨(c i p).mpr ⟨r,ir,(rp_proj_pair_l k.1 tag false).mpr rfl⟩,
      (e i a).mpr ⟨r,ir,(rp_proj_pair_l k.1 tag true).mpr rfl⟩⟩
  · rintro ⟨ip,ia⟩
    obtain ⟨r,ir,rp⟩ := (c i p).mp ip
    obtain ⟨s,is,sa⟩ := (e i a).mp ia
    have eq := run.1.2.1.2 i s r is ir
    subst s
    obtain ⟨_,_,_,p',a',_,_,_,_,_,tag,_⟩ := cl_name_run_at_l k run ir
    have ep : p = p' := (rp_proj_pair_l k.1 tag false).mp rp
    have ea : a = a' := (rp_proj_pair_l k.1 tag true).mp sa
    exact ⟨r,ir,ep.symm ▸ ea.symm ▸ tag⟩

variable (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K
local notation "W[" src "," R₀ "]" => smdl_structure_l I (R := R₀) (And.left (And.right (And.left src)))

theorem Co_prepared_q_d.name_counted_iff_l {ω Ω A z X p₀ u x : M.Domain}
    {v₀ : Fin 29 → M.Domain} (Q : Co_prepared_q_d CM ω Ω A z X p₀ u x v₀)
    (p : W[Q.src,Q.R].Domain) : Kh_counted_d Q.w p ↔ Kh_counted_in_d Q.D ω p.val := by
  let ρ : Env W[Q.src,Q.R] 2 := ⟨Fin.cases Q.w (fun _ => p),fun _ => p⟩
  have h := (cl_name_counted_sat_l Q.kpD.1 ρ (.bound 0) (.bound 1)).symm.trans
    (kh_counted_native_sat_l Z Q.src Q.transitive ρ (.bound 0) (.bound 1))
  change Kh_counted_d Q.w p ↔ Kh_counted_in_d Q.D Q.w.val p.val at h
  simpa only [Q.omega_eq] using h

/-- 任意内部短递归前段给出同一准备行中的两张内部 HC 列。 -/
theorem Co_prepared_q_d.name_short_columns_l {ω Ω A z X p₀ u x H : M.Domain}
    {v₀ : Fin 29 → M.Domain} (Q : Co_prepared_q_d CM ω Ω A z X p₀ u x v₀)
    (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z) (hΩ : M.IsHartogsNumber I Ω ω) (hH : H_d I Ω H)
    {ρ : Env W[Q.src,Q.R] 10} (w : ρ.bound 0 = Q.w)
    {F β : W[Q.src,Q.R].Domain} (βκ : W[Q.src,Q.R].mem β Q.k)
    (run : W[Q.src,Q.R].IsRecursiveSequence (kp_pair_l Q.kpD) (cl_name_run_schema_l.denote ρ) F β) :
    ∃ C E : W[Q.src,Q.R].Domain,
      W[Q.src,Q.R].IsSequenceOfLength (kp_pair_l Q.kpD) C β ∧
      W[Q.src,Q.R].IsSequenceOfLength (kp_pair_l Q.kpD) E β ∧
      Kh_counted_in_d Q.D ω C.val ∧ Kh_counted_in_d Q.D ω E.val ∧
      ∀ i p e, Cl_name_read_d F i p e ↔ Rd_entry_d i p C ∧ Rd_entry_d i e E := by
  obtain ⟨C,E,cf,ef,read⟩ := cl_name_run_columns_l Q.kpD run
  have hc {i r p e} (ir : Rd_entry_d i r F) (tag : KPair_d (W[Q.src,Q.R]) r p e) :
      Kh_counted_in_d Q.D ω p.val ∧ Kh_counted_in_d Q.D ω e.val := by
    obtain ⟨_,_,_,p',e',_,_,_,_,_,tag',hp,he,_⟩ := cl_name_run_at_l Q.kpD run ir
    obtain ⟨rfl,rfl⟩ := kpair_injective_l _ tag tag'
    exact ⟨(Q.name_counted_iff_l CM p).mp (w ▸ hp),(Q.name_counted_iff_l CM e).mp (w ▸ he)⟩
  have xh i p (ip : Rd_entry_d i p C) : Kh_counted_in_d Q.D ω p.val := by
    obtain ⟨e,ie⟩ := (ef.2.2 i).mp ((cf.2.2 i).mpr ⟨p,ip⟩)
    obtain ⟨r,ir,tag⟩ := (read i p e).mpr ⟨ip,ie⟩
    exact (hc ir tag).1
  have yh i e (ie : Rd_entry_d i e E) : Kh_counted_in_d Q.D ω e.val := by
    obtain ⟨p,ip⟩ := (cf.2.2 i).mp ((ef.2.2 i).mpr ⟨e,ie⟩)
    obtain ⟨r,ir,tag⟩ := (read i p e).mpr ⟨ip,ie⟩
    exact (hc ir tag).2
  exact ⟨C,E,cf,ef,Q.name_run_seq_counted_l CM hw zero hΩ hH βκ cf xh,
    Q.name_run_seq_counted_l CM hw zero hΩ hH βκ ef yh,read⟩

end YesMetaZFC.SetTheory.Pmax
