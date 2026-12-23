import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportNames
import YesMetaZFC.SetTheory.Collapse.RelationSequence

/-! # 同时实现相邻边的测试排除支撑商下降列
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}
variable {ω A₀ X e R d i x y r z h D F q p u B L Q T G ζ : M.Domain}

set_predicate Ew_descend_d / ew_descend_m (d ζ L i e) in M using (Extensional M) :=
  ⟪∃ r p q, Formula.satisfies_isSuccessor_iff(r,i) ∧
    rd_entry0_sat_l(i,p,L) ∧ rd_entry0_sat_l(r,q,L) ∧
    ∀ x y, Ew_value_d(d,ζ,q,e,x) → Ew_value_d(d,ζ,p,e,y) → x ∈ y⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 下降列只需要同时实现可数多个测试。测试以一张实际二元关系 Q 编码。 -/
theoremₛ Ew_raw_d.wf_of_joint_l (hw : M.IsOmega ω) (dc : Dc_d I ω)
    (raw : Ew_raw_d ω d ζ A₀ X F G R)
    (joint : ∀ Q, (∀ i, M.mem i ω → Ew_big_d ω d ζ F (fun e => Rd_entry_d i e Q)) →
      ∃ e, Fn0_d ζ d e ∧ ∀ i, M.mem i ω → Rd_entry_d i e Q) : Wf_rel_d G R := by
  apply wf_of_no_desc_l Z dc
  intro L fl desc
  obtainₛ D,sp := ⟪ζ ⟶ d⟫ using I
  obtainₛ B,add := ⟪ω ∪ D⟫
  obtainₛ Q,rel,row := ⟪i,e ∈ B | Ew_descend_d(d,ζ,L,i,e)⟫ using I
  have big i (iw : M.mem i ω) : Ew_big_d ω d ζ F (fun e => Rd_entry_d i e Q) := by
    haveₛ⟨r,succ,rw⟩ := hw.1.2 i iw
    haveₛ⟨p,_,ip⟩ := fl.2.1 i iw
    haveₛ⟨q,_,rq⟩ := fl.2.1 r rw
    have cmp := ((raw.edge q p).mp (desc i r p q succ ip rq)).2.2
    exact ((ew_cmp_iff_l false).mp cmp).mono_l fun e fe h => (row i e).mpr
      ⟨(add i).mpr (.inl iw),(add e).mpr (.inr ((sp e).mpr (fn0_function_l k fe))),r,p,q,succ,ip,rq,h⟩
  haveₛ⟨e,fe,all⟩ := joint Q big
  obtainₛ T,read := ⟪x ∈ X | ∃ i ∈ ω, ∃ p ∈ G, rd_entry0_sat_l(i,p,L) ∧ Ew_value_d(d,ζ,p,e,x)⟫
  have nonempty : ∃ x, M.mem x T := by
    haveₛ⟨z,_,zw⟩ := hw.1.1
    haveₛ⟨p,pg,zp⟩ := fl.2.1 z zw
    haveₛ⟨x,xx,px,_⟩ := ((raw.node p).mp pg).value_l k fe
    exact ⟨x,(read x).mpr ⟨xx,z,zw,p,pg,zp,px⟩⟩
  haveₛ⟨x,xt,min⟩ := KP.mem_minimal_exists_d k nonempty
  haveₛ⟨_,i,iw,p,_,ip,px⟩ := (read x).mp xt
  haveₛ⟨_,_,r,u,q,_,iu,rq,step⟩ := (row i e).mp (all i iw)
  obtain rfl := (fn0_function_l k fl).1.2 i p u ip iu
  obtain ⟨rw,qg⟩ := fl.bound_l rq
  haveₛ⟨y,yx,qy,_⟩ := ((raw.node q).mp qg).value_l k fe
  exact min y ((read y).mpr ⟨yx,r,rw,q,qg,rq,qy⟩)
    (step y x qy px)

end YesMetaZFC.SetTheory.LargeCardinal
