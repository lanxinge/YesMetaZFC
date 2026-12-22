import YesMetaZFC.SetTheory.LargeCardinal.Extender.NameInterpretation

/-! # 低名字上的谓词询问

第一个实参是名字，第二个实参是低层中的集合 x。公式判断名字的值是否属于 j(x)。
取 x 为被动谓词的低迹即得被动标记，取 x 为合法测度测试即得原活动询问。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {A W R e S χ β X Y j L F E B d' : M.Domain}

set_predicate Eg_request_d / eg_request_m (V d C p x u n q f) in M :=
  ⟪rd_triple0_sat_l(p,n,q,f) ∧ ∃ D ∈ V, Eg_power_d(V,d,n,D) ∧
    ∃ T ∈ V, Eg_inverse_d(D,C,f,x,T) ∧ kpair0_sat_l(u,q,T)⟫

theoremₛ eg_request_delta_l {l} (V d C p x u n q f : Term l) :
    (eg_request_m V d C p x u n q f).IsDelta0 :=
  .conj (rd_triple0_delta_l ..) (.existsMem _ (.conj (eg_power_delta_l ..)
    (.existsMem _ (.conj (eg_inverse_delta_l ..) (kpair0_delta_l ..)))))

variable (hs : Spred_d I e W R S)
local_alias "N" => smdl_structure_l I (R := S) hs.1.2.1
variable (ρ : Env N 4)
local_alias "ω" => (ρ.bound 0).val
local_alias "V" => (ρ.bound 1).val
local_alias "d" => (ρ.bound 2).val
local_alias "C" => (ρ.bound 3).val
variable (hw : M.IsOmega ω) (tw : M.TransitiveSet W)
    (ob : M.IsOrdinal β) (lv : InnerModel.Ja_value_d A β V) (dv : M.mem d V)
include hw tw ob lv dv

variable (cv : M.mem C V) (vx : M.MemberSubset V X) (emb : Ra_delta_map_d k X Y j)
    (trace : Eg_trace_d ω d L X j F) (cl : M.MemberSubset χ L) (piece : Eg_piece_d ω χ F V R)
include cv vx emb trace cl piece

theoremₛ eg_request_formula_l :
    ∃ ψ : BinarySchema 4, ∀ (p x : N.Domain) (y z : M.Domain),
      Eg_denote_d ω V j d χ C p.val y → M.mem x.val V → Rd_entry_d x.val z j →
      (ψ.denote ρ p x ↔ M.mem y z) := by
  let body : Formula 1 10 := eg_request_m (.bound 7) (.bound 8) (.bound 9) (.bound 5)
    (.bound 4) (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  have closed : body.FreeClosed := by simp -implicitDefEqProofs [body]
  let test : Formula 1 10 := .conj (.mem .newest .newest) (pr_base_m body)
  have ct : test.FreeClosed := ⟨⟨rfl,rfl⟩,pr_base_closed_l _ closed⟩
  let ψ : BinarySchema 4 := {
    code := closedₛ[(rt_exists_closed_l (d := 6) (n := 4) test).mpr ct] rt_exists_m 4 test }
  refine ⟨ψ,fun p x y z den xv xz => ?_⟩
  obtain_dep ⟨n,q,f,tag,name,val⟩ := den
  apply Iff.trans _ (name.belongs_l Z hw ob lv dv vx cv emb trace cl piece val xv xz).symm
  have read (v : Fin 4 → N.Domain) :
      Formula.satisfies (rt_push_d ((ρ.push p).push x) 4 v) test ↔
        M.mem (v 0).val R ∧ Eg_request_d V d C p.val x.val (v 0).val (v 1).val (v 2).val (v 3).val := by
    let η := rt_push_d ((ρ.push p).push x) 4 v
    refine (Formula.satisfies_conj_iff η _ _).trans (and_congr ?_ ?_)
    · exact (Formula.satisfies_mem_iff η .newest .newest).trans (spred_read_l I k hs (v 0).val (v 0).val).1
    · apply (pr_base_sat_l I k hs tw η body (eg_request_delta_l ..)).trans
      exact eg_request_sat_l Z.1 ..
  simp only [ψ,schema_read,rt_exists_sat_l,read]
  constructor
  · rintro ⟨v,ur,tag',D,Dv,pow,T,tv,inv,entry⟩
    obtain ⟨rfl,rfl,rfl⟩ := tag.unique_l tag'
    exact ⟨D,Dv,pow,T,tv,inv,_,entry,ur⟩
  · rintro ⟨D,Dv,pow,T,tv,inv,u,pair,ur⟩
    have uw := hs.2.1 u ur
    have qw := (po_pair_bound_l tw uw pair).1
    let v : Fin 4 → N.Domain := fun i =>
      [⟨u,uw⟩,⟨n,tw _ (ρ.bound 0).property n name.1⟩,⟨q,qw⟩,⟨f,tw _ (ρ.bound 1).property f name.2.2.1⟩].get i
    exact ⟨v,ur,tag,D,Dv,pow,T,tv,inv,pair⟩

end YesMetaZFC.SetTheory.LargeCardinal
