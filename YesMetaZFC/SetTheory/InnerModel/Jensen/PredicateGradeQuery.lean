import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeProgram

/-! # 由下一张纯理论直接分离
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j i y a b r A n z t D F q p u v w α E : M.Domain}
variable {B Q s T G a' σ κ θ p' K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl

omit oa lx cl in
/-- 将矩阵编为一个实际内部程序，保留一个程序实参和一个表输入。 -/
theoremₛ Rg_def_d.program_l (tr : M.TransitiveSet X) (cx : Rd_closed_d X)
    (sub : M.MemberSubset σ X) {Φ : M.Domain → Prop}
    (test : Rg_def_d hs D σ (n := 1) (fun v => Φ (v 0))) :
    ∃ a n F r j s, Ss1_formula_d I ω a n F r ∧ M.mem j ω ∧ M.mem s X ∧
      ∀ i, M.mem i X → (Φ i ↔ ∃ w, Rg_input_d X D σ w ∧ Ssk_wit_d I ω c X w a j s i) := by
  haveₛ⟨Ψ,def',read⟩ := test
  have swap := def'.reindex_l (Fin.cases (1 : Fin 2) (fun _ => 0))
  let rel := fun i w => Ψ (Fin.cases w (fun _ => i))
  haveₛ⟨a,n,F,r,j,s,code,jw,sx,run⟩ := Rs_def_d.binary_program_l Z hs hw tr cx
    (Φ := rel) (swap.congr_l fun v _ => by
      unfold rel
      apply iff_of_eq
      apply congrArg Ψ
      rowₛ)
  refine ⟨a,n,F,r,j,s,code,jw,sx,fun i ix => (read (fun _ => i) (fun _ => ix)).trans ?_⟩
  exact exists_congr fun w => and_congr_right fun hit => (run w i (hit.mem_l Z cx sub) ix).symm

/-- 在整张纯理论里用一个固定截面读出单表查询。
程序、槽号和赋值都并入外部参数 p，低一级理论由查询自身提供。 -/
theoremₛ Rg_def_d.query_l (sub : M.MemberSubset σ X)
    (next : Rth_next_d k ω c X θ D σ G)
    {Φ : M.Domain → Prop} (test : Rg_def_d hs D σ (n := 1) (fun v => Φ (v 0))) :
    ∃ p t, M.mem p X ∧ M.mem t X ∧
      ∀ κ Q, M.IsOrdinal κ → M.MemberSubset κ X → Rth_at_d G κ p Q →
        ∀ i, Rd_entry_d i t Q ↔ M.mem i κ ∧ Φ i := by
  have tr := ja_value_trans_l K lx
  haveₛ⟨a,n,F,r,j,s,code,jw,sx,read⟩ := test.program_l Z hw hs tr cl.1 sub
  have ax := ja_sformula_mem_l Z hw oa lx sx code.1
  have jx := ja_nat_subset_l Z hw lx sx _ jw
  haveₛ⟨p,tag⟩ := pc_triple_exists_l k a j s
  have px := cl.1 .triple a j s ax jx sx p (rd_triple_value_l Z.1 tag)
  haveₛ⟨t,tx,query⟩ := rg_column_l Z hs hw tr cl.1
  refine ⟨p,t,px,tx,fun κ Q ok kx tab i =>
    (query.next_l cl.1 sub next tab ok kx).trans (and_congr_right fun ik => ?_)⟩
  refine Iff.trans ?_ (read i (kx _ ik)).symm
  constructor
  · rintro ⟨b,bs,q,qx,T,nt,hit,u,⟨z,qt,y,bz,py⟩,p',w,a',j',s',pw,tag',eval⟩
    obtain ⟨rfl,rfl⟩ := I.injective py pw
    obtain ⟨rfl,rfl,rfl⟩ := tag.unique_l tag'
    have input : Rg_input_d X D σ y := ⟨b,bs,q,qx,T,nt,hit,z,qt,bz⟩
    have yx := input.mem_l Z cl.1 sub
    exact ⟨y,input,(rs_run_iff_l Z hs hw oa lx cl
      (kx _ ik) yx code jw sx).mp eval⟩
  rintro ⟨w,input,good⟩
  have wx := input.mem_l Z cl.1 sub
  obtain ⟨b,bs,q,qx,T,nt,hit,z,qt,bz⟩ := input
  haveₛ⟨u,pw⟩ := I.total p w
  exact ⟨b,bs,q,qx,T,nt,hit,u,⟨z,qt,w,bz,pw⟩,p,w,a,j,s,pw,tag,
    (rs_run_iff_l Z hs hw oa lx cl (kx _ ik) wx code jw sx).mpr good⟩

/-- 查询的定义域在本级投射以下时，求出它在源中的精确真值集。 -/
theoremₛ Rg_def_d.section_l (sub : M.MemberSubset σ X) (next : Rth_next_d k ω c X θ D σ G)
    (ok : M.IsOrdinal κ) (kx : M.MemberSubset κ X) (full : Rth_full_d X G κ)
    {Φ : M.Domain → Prop} (test : Rg_def_d hs D σ (n := 1) (fun v => Φ (v 0))) :
    ∃ E, M.mem E X ∧ ∀ i, M.mem i E ↔ M.mem i κ ∧ Φ i := by
  haveₛ⟨p,t,px,tx,query⟩ := test.query_l Z hw oa lx hs cl sub next
  haveₛ⟨Q,qx,tab⟩ := full _ px
  haveₛ⟨E,ex,read⟩ := cl.1.exists_l k .fiber qx tx qx
  exact ⟨E,ex,fun i => (read i).trans (query _ _ ok kx tab i)⟩

end YesMetaZFC.SetTheory.InnerModel
