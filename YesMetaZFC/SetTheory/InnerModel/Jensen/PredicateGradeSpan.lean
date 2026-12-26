import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeKinds
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterUniform

/-! # 由低域单值生成整个带谓词层
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R d i a b A n h D p u v w α η B Q U N : M.Domain}
variable {ξ ρ σ K : M.Domain}

/-- 由低域 U 和一个同级关系单值生成全体 X。
不要求关系在没有用到的码上是单值的。 -/
def Ru_span_d {I : kpair_convention_l.Interpretation M} (hs : Spred_d I c X B R)
    (g : Ru_kind M) (U : M.Domain) : Prop :=
  ∃ Φ : M.Domain → M.Domain → Prop, Ru_def_d hs g (n := 2) (fun v => Φ (v 0) (v 1)) ∧
    ∀ w, M.mem w X → ∃ u, M.mem u U ∧ ∀ v, M.mem v X → (Φ u v ↔ v = w)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 显式保留正在使用的理论输入 w。这样可逐个检查成功见证的低名字。 -/
def Rp_request_d (l : M.Models KP) (hs : Spred_d (kp_pair_l l) c X B R)
    (p w Q z : M.Domain) : Prop :=
  ∃ u, M.mem u X ∧ KPair_d M u p w ∧ Rp_eval_d l hs z Q u

theoremₛ rp_request_l (hs : Spred_d I c X B R) (tr : M.TransitiveSet X)
    (px : M.mem p X) :
    Rs_def_d hs (n := 3) (fun v => Rp_request_d k hs p (v 0) (v 1) (v 2)) := by
  haveₛ⟨φ,pr,hc,read⟩ := rp_eval_l Z hs tr
  let N := smdl_structure_l I (R := R) hs.1.2.1
  have pair : Rs_def_d hs (n := 4) (fun v => KPair_d M (v 0) p (v 1)) :=
    rs_delta_l Z hs tr envₛ[p] (by rowₛ)
      (set! (v w _ _ p) ⟪⌜kpair0_m⌝ₚ(v,p,w)⟫)
      (kpair0_delta_l ..) (by closedₛ) (fun _ => kpair0_sat_l Z.1 ..)
  let arg : Fin 3 → Fin 4 := fun i => [3,2,0].get i
  have eval : Rs_def_d hs (n := 4) (fun v => Rp_eval_d k hs (v 3) (v 2) (v 0)) := by
    let ξ : Env N 0 := ⟨Fin.elim0,fun _ => ⟨p,px⟩⟩
    have test : Rs_def_d hs (n := 3) (fun v => Rp_eval_d k hs (v 0) (v 1) (v 2)) :=
      ⟨0,ξ,φ,pr,hc,fun v => read (rt_push_d ξ 3 v)⟩
    exact test.reindex_l arg
  exact (pair.and_l eval).exists_l

/-- 参数 p 固定后，释放两个实参。若本级允许低理论，
唯一的查询名 w 直接和 p 配成默认值，不再升阶。 -/
theoremₛ rp_value_l (hs : Spred_d I c X B R) (tr : M.TransitiveSet X)
    (g : Ru_kind M) (px : M.mem p X) :
    Ru_def_d hs g (n := 2) (fun v => Rp_value_d k hs g p (v 0) (v 1)) := by
  cases g with
  | one =>
    haveₛ⟨φ,pr,hc,read⟩ := rp_eval_l Z hs tr
    let N := smdl_structure_l I (R := R) hs.1.2.1
    let η : Env N 1 := envₛ[⟨p,px⟩]
    have test : Rs_def_d hs (n := 2) (fun v => Rp_eval_d k hs (v 0) (v 1) p) :=
      ⟨1,η,φ,pr,hc,fun v => read (rt_push_d η 2 v)⟩
    refine (test.reindex_l (fun i => ([1,0] : List (Fin 2)).get i)).congr_l fun _ _ =>
      ⟨fun h => ⟨p,px,rfl,h⟩,?_⟩
    rintro ⟨v,_,eq,h⟩
    change v = p at eq
    exact eq ▸ h
  | step _ _ D σ =>
    refine ⟨_,rp_request_l Z hs tr px,fun v _ => ⟨?_,?_⟩⟩
    · rintro ⟨u,ux,⟨w,hit,key⟩,val⟩
      exact ⟨w,hit,u,ux,key,val⟩
    rintro ⟨w,hit,u,ux,key,val⟩
    exact ⟨u,ux,⟨w,hit,key⟩,val⟩

/-- 有限序数支持本身就在相应投射层中。 -/
theoremₛ Rp_gen_d.span_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X) {g : Ru_kind M} (px : M.mem p X)
    (gen : Rp_gen_d ω ρ hs g p) (lim : M.IsLimitOrdinal ρ) (low : M.MemberSubset ρ X)
    (cu : Rd_closed_d U) (sub : M.MemberSubset ρ U) : Ru_span_d hs g U := by
  haveₛ⟨a,ar⟩ := lim.2.1
  refine ⟨Rp_value_d k hs g p,rp_value_l Z hs (ja_value_trans_l K lx) g px,fun w wx => ?_⟩
  haveₛ⟨Q,_,fin,qr,one⟩ := (gen w wx).uniform_l Z hw oa lx hs cl lim low
  exact ⟨Q,rd_finite_mem_l Z hw cu (sub _ ar) fin (fun _ h => sub _ (qr _ h)),one⟩

variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R)
include hw oa lx hs
variable {g : Ru_kind M} (ready : Ru_ready_d k ω c X d g)
include ready

theoremₛ ru_identity_l : Ru_span_d hs g X := by
  haveₛ⟨p,px⟩ := hs.1.2.1
  have id' : Rs_def_d hs (n := 2) (fun v => v 1 = v 0) :=
    rs_delta_l Z hs (ja_value_trans_l K lx) envₛ[p] (by rowₛ)
      (set! (a b _) ⟪b = a⟫) (.atom ..) (by closedₛ) (fun _ => Formula.satisfies_extensionalEq_iff_eq Z.1 ..)
  exact ⟨fun u v => v = u,ready.first_l Z hw oa lx hs id',fun w wx => ⟨w,wx,fun _ _ => Iff.rfl⟩⟩

end YesMetaZFC.SetTheory.InnerModel
