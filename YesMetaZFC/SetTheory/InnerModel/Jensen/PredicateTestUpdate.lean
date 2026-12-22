import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestBoolean

/-! # 以有限项更新赋值

输入 ⟨i,⟨z,s⟩⟩ 时，把 s 的第 i 项改成 z。只需在层内找一个容纳
实参和旧赋值各值的传递集，无需求出整个赋值空间。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A α X B L c R n G H q y : M.Domain}

variable (e : Extensional M) in
private set_predicate Ra_up_wit_d / ra_up_wit_m (T q y) in M using e :=
  ⟪∃ i ∈ T, ∃ z ∈ T, ∃ s ∈ T, ∃ b ∈ T, rd_triple0_sat_l(q,i,z,s) ∧
    i ∈ b ∧ fn0_sat_l(b,T,s) ∧ Se_update0_d(b,T,s,i,z,y)⟫

private theoremₛ ra_up_wit_delta_l {d} (T q y : Term d) : (ra_up_wit_m T q y).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (rd_triple0_delta_l ..) (.conj (.mem ..) (.conj (fn0_delta_l ..) (se_update0_delta_l ..)))))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z in
private theoremₛ ra_up_one_l {w} (a : ∃ T, M.mem T X ∧ Ra_up_wit_d T q y)
    (b : ∃ T, M.mem T X ∧ Ra_up_wit_d T q w) : y = w := by
  obtain_dep ⟨_,_,_,_,_,zt,_,_,_,_,t,ib,fs,sy⟩ := a
  obtain_dep ⟨_,_,_,_,_,zt',_,_,_,_,t',ib',fs',sw⟩ := b
  obtain ⟨rfl,rfl,rfl⟩ := t.unique_l t'
  exact senv_update_unique_l I Z.1 ((se_update0_l k fs ib zt).mp sy) ((se_update0_l k fs' ib' zt').mp sw)

variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lev : Ja_value_d B α X)
  (closed : Ra_closed_d A X) (well : M.IsSetCodedWellOrder I L X) (hs : Spred_d I c X A R)
  (g : Ra_grade_d k ω A X L n G H)
include hw oa lev closed well hs g

/-- 一个项同时处理所有内部有限赋值、合法槽位与替换值。 -/
theoremₛ Ra_grade_d.update_l :
    ∃ p, M.mem p X ∧ ∀ ⦃i z s b q y⦄, M.mem b ω → M.mem i b → M.mem z X →
      M.IsSetFunctionFromTo I s b X → Rd_triple_d q i z s → Senv_update_d I s i z y →
      Ra_tm_d k X G p q y := by
  have t := ja_base_l K oa lev hs.1.2.1
  let φ := ra_up_wit_m (.newest : Term 3) (.bound 2) (.bound 1)
  have hd : φ.IsDelta0 := ra_up_wit_delta_l ..
  have cl : φ.FreeClosed := ra_up_wit_m_freeClosed _ _ _ rfl rfl rfl
  let D (q y : M.Domain) := ∃ T, M.mem T X ∧ Ra_up_wit_d T q y
  have read (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 2) :
      Formula.satisfies ρ (.existsE (pr_base_m φ)) ↔ D (ρ.bound 1).val (ρ.bound 0).val := by
    have val (u : {x // M.mem x X}) : Formula.satisfies (ρ.push u) (pr_base_m φ) ↔
        Ra_up_wit_d u.val (ρ.bound 1).val (ρ.bound 0).val :=
      (pr_base_sat_l I k hs t.trans _ φ hd).trans (ra_up_wit_sat_l Z.1 _ .newest (.bound 2) (.bound 1))
    rw [Formula.satisfies_exists_iff]
    exact ⟨fun ⟨u,h⟩ => ⟨u.val,u.property,(val u).mp h⟩,fun ⟨u,ux,h⟩ => ⟨⟨u,ux⟩,(val ⟨u,ux⟩).mpr h⟩⟩
  obtain_dep ⟨p,px,run⟩ := g.partial_l Z hw oa lev closed well hs (D := D)
    (.existsE (.bounded (.pure hd))) (pr_base_closed_l φ cl) read (fun _ _ _ _ _ _ => ra_up_one_l Z)
  refine ⟨p,px,?_⟩
  intro i z s b q y bw ib zx fn code upd
  have sx := rd_finite_seq_mem_l Z hw t.closed zx bw fn
  have bx := ja_nat_subset_l Z hw lev zx b bw
  have ix := t.trans b bx i ib
  have qx := t.closed .triple i z s ix zx sx q (rd_triple_value_l Z.1 code)
  have yx := rd_finite_seq_mem_l Z hw t.closed zx bw (upd.function_l I fn ib zx)
  obtain_dep ⟨v,vx,tag⟩ := t.closed.pair_l k qx bx
  obtain_dep ⟨T,tx,tr,vt⟩ := ja_transitive_enclosure_l Z lev vx
  have ⟨qt,bt⟩ := tag.mem_l M tr vt
  obtain_dep ⟨r,zs,ir⟩ := code
  have ⟨it,rt⟩ := ir.mem_l M tr qt
  have ⟨zt,st⟩ := zs.mem_l M tr rt
  have ft : M.IsSetFunctionFromTo I s b T := by
    refine ⟨fn.1,fn.2.1,fun j jb => ?_⟩
    obtain_dep ⟨u,_,ju⟩ := fn.2.2 j jb
    exact ⟨u,(rd_entry_transitive_l tr st ju).2,ju⟩
  have fs := fn0_of_function_l k ft
  exact run qx yx ⟨T,tx,i,it,z,zt,s,st,b,bt,⟨r,zs,ir⟩,ib,fs,(se_update0_l k fs ib zt).mpr upd⟩

end YesMetaZFC.SetTheory.InnerModel
