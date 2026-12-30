import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaForm
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProjectum
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaQuery

/-! # 一级存在式与模型内部程序的双向读取
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j d i x a b r A n z t h D F q p v w α : M.Domain}
variable {η m E B s N ρ K Φ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hs : Spred_d I c X B R)
local_alias "N" => smdl_structure_l I (R := R) hs.1.2.1

section
variable {n m : Nat} {Φ Ψ : (Fin n → M.Domain) → Prop}

include Z hs in
/-- 传递域上可以直接用原始的有界公式书写一张图。 -/
theoremₛ rs_delta_l (tr : M.TransitiveSet X) (ρ : Env M m)
    (params : ∀ i, M.mem (ρ.bound i) X) (φ : Formula 1 (m+n)) (d : φ.IsDelta0)
    (cl : φ.FreeClosed) (read : ∀ v, Formula.satisfies (rt_push_d ρ n v) φ ↔ Φ v) :
    Rs_def_d hs Φ := by
  haveₛ⟨x,xx⟩ := hs.1.2.1
  let η : Env N m := ⟨fun i => ⟨ρ.bound i,params i⟩,fun _ => ⟨x,xx⟩⟩
  refine ⟨m,η,pr_base_m φ,.bounded (.pure d),pr_base_closed_l φ cl,fun v =>
    (pr_base_sat_l I k hs tr _ _ d).trans ((Formula.closed_env_l φ cl ?_).trans (read _))⟩
  funext i
  by_cases hi : i.val < n
  · let j : Fin n := ⟨i.val,hi⟩
    exact (congrArg Subtype.val (rt_push_new_l η v j)).trans
      (rt_push_new_l ρ (fun t => (v t).val) j).symm
  let j : Fin m := ⟨i.val-n,by omega⟩
  have eq : i = (⟨n+j.val,by omega⟩ : Fin (m+n)) := Fin.ext (show i.val = n+(i.val-n) by omega)
  rw [eq]
  exact (congrArg Subtype.val (rt_push_old_l η v j)).trans
    (rt_push_old_l ρ (fun t => (v t).val) j).symm
end

variable (hw : M.IsOmega ω)
include Z hw

/-- 把一次外部书写的存在式编为源里的实际程序，保留全部有限参数。 -/
theoremₛ Rs_def_d.set_l (tr : M.TransitiveSet X) {Φ : M.Domain → Prop}
    (def' : Rs_def_d hs (n := 1) (fun v => Φ (v 0)))
    (dx : M.MemberSubset D X) :
    ∃ E, Ra_s1_subset_d I ω c X D E ∧ ∀ z, M.mem z E ↔ M.mem z D ∧ Φ z := by
  haveₛ⟨n,ρ,φ,pr,cl,read⟩ := def'
  haveₛ⟨p,px⟩ := hs.1.2.1
  haveₛ⟨a,m,F,r,i,b,s,ha,iw,bw,fn,sat⟩ := pr_s1_query_l Z hw hs tr
    (fun _ h => h) px pr cl ρ (fun j => (ρ.bound j).property)
  obtainₛ E,eq := ⟪z ∈ D | Ssk_wit_d(ω,c,X,p,a,i,s,z)⟫ using I
  refine ⟨E,⟨a,m,F,r,b,s,p,i,ha,bw,fn,px,iw,eq⟩,fun z => (eq z).trans (and_congr_right fun zd => ?_)⟩
  let x : N.Domain := ⟨z,dx _ zd⟩
  exact (sat x).trans (read (fun _ => x))

theoremₛ Rs_def_d.code_l (tr : M.TransitiveSet X)
    (def' : Rs_def_d hs (n := 1) (fun v => M.mem (v 0) E)) (sub : M.MemberSubset E X) :
    Ra_s1_subset_d I ω c X X E := by
  haveₛ⟨F,code,eq⟩ := Rs_def_d.set_l Z hs hw tr (Φ := fun z => M.mem z E) def' (D := X) (fun _ h => h)
  exact Z.1.eq_of_same_members F E (fun z => (eq z).trans (and_iff_right_of_imp (sub z))) ▸ code

/-- 反向读取包括模型内部任意有限长度的程序。先把程序、输入位置和赋值
打包为一个名字，再用固定的存在式核验它在给定参数处的值。 -/
theoremₛ Ra_s1_subset_d.form_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (amen : Ra_closed_d B X) (def' : Ra_s1_subset_d I ω c X X E) :
    Rs_def_d hs (n := 1) (fun v => M.mem (v 0) E) := by
  haveₛ⟨a,n,F,r,b,s,p,i,ha,bw,fn,px,iw,read⟩ := def'
  have tr := ja_value_trans_l K lx
  have ax := ja_sformula_mem_l Z hw oa lx px ha.1
  have ix := ja_nat_subset_l Z hw lx px i iw
  have sx := rd_finite_seq_mem_l Z hw amen.1 px bw fn
  haveₛ⟨q,key⟩ := pc_triple_exists_l k a i s
  have qx := amen.1 .triple a i s ax ix sx q (rd_triple_value_l Z.1 key)
  haveₛ⟨w,wx,tag⟩ := amen.1.tag_l k 1 qx
  haveₛ⟨φ,pr,cl,law₀⟩ := rnm_value_formula_l Z
  have eval := law₀ hs tr
  let ρ : Env N 2 := ⟨Fin.cases ⟨w,wx⟩ (fun _ => ⟨p,px⟩),fun _ => ⟨p,px⟩⟩
  let sw : Fin 3 → Fin 3 := Fin.cases 1 (Fin.cases 0 (fun _ => 2))
  refine ⟨2,ρ,φ.rename sw,pr.bind_l (fun j => .bound (sw j)),
    (Definitional.Formula.freeClosed_rename sw φ).mpr cl,fun v => ?_⟩
  rw [Formula.satisfies_rename]
  exact (eval _).trans ((Rnm_value_d.program_l Z hw oa lx hs amen px (v 0).property ha iw sx tag key qx).trans
    ((and_iff_right (v 0).property).symm.trans (read _).symm))

end YesMetaZFC.SetTheory.InnerModel
