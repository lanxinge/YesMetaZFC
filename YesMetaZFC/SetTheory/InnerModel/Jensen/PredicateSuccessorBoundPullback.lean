import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSuccessorBoundQuestion
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedReadRelation

/-! # 后继末界化为一位参数与原界
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R i x A V n z h D q p w α η B T U W ξ ζ : M.Domain}
variable {ρ θ K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R)
include Z hw oa lx hs

/-- 已有 ξ 上关于末位扩充包 q 的理论，就有 ξ+1 上关于原参数 p 的理论。
查询实参可以在任意多处取值 ξ。计算仅用同级查询和载体内的有界分离。 -/
theoremₛ Rth_positive_d.successor_l (cl : Ra_closed_d B X)
    (layer : Rg_level_d k ω c X θ n D ρ) (ir : M.mem ξ ρ) (wi : M.MemberSubset ω ξ)
    (next : M.SuccessorOf ζ ξ) (px : M.mem p X) (qx : M.mem q X) (pop : Rsu_pop_d q p ξ)
    (tx : M.mem T X) (tab : Rth_positive_d k ω c X D ρ ξ q T)
    (high : Rth_positive_d k ω c X D ρ ζ p W) : M.mem W X := by
  have tr := ja_value_trans_l K lx
  haveₛ⟨_,_,_,lb,lu,hu,ux⟩ := layer.initial
  have low : M.MemberSubset ρ X := fun _ h => ux _ ((hu _).mp h).1
  have wx := low _ layer.wide
  haveₛ⟨iu,ord⟩ := (hu _).mp ir
  haveₛ⟨i,ib,V,lv,iv⟩ := (ja_limit_l K lb lu _).mp iu
  have vx := ux _ (ja_value_mem_l K ib lv lu)
  have tv := ja_value_trans_l K lv
  have cv := (ja_value_closed_l K (lb.1.mem ib) lv).1
  have zv := rd_succ_closed_l k cv iv next
  have ix := ux _ iu
  have zx := tr _ vx _ zv
  let Φ := fun x (_ : M.Domain) => ∃ w, Rg_input_d X D ρ w ∧ Rsu_read_d k ω c X q w x
  have test := rsu_question_l Z (D := D) (ρ := ρ) hw oa lx hs cl wx qx
  haveₛ⟨C,cx,read⟩ := test.relation_l Z (Φ := Φ) hw oa lx hs qx layer ir wi tx tab
  have law {z x} (zv' : M.mem z V) (code : Rsu_entry_d V ω ξ ζ z x) :
      Rd_entry_d x x C ↔ M.mem z W := by
    have scope := (code.scope_l k).2
    refine (read x x scope scope).trans (Iff.trans ?_ (high.ask_l Z cl.1 low px).symm)
    exact exists_congr fun w => and_congr Iff.rfl (code.read_l Z ord hw vx ix zx px (tr _ vx _ zv') pop next)
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ set! (z V ω ξ ζ C) ⟪∃ x ∈ V, ⌜rsu_entry_m⌝ₚ(V,ω,ξ,ζ,z,x) ∧ ⌜rd_entry0_m⌝ₚ(x,x,C)⟫
    delta0 := deltaₛ .existsMem _ (.conj (rsu_entry_delta_l ..) (rd_entry0_delta_l ..)) }
  let η := envₛ[V,ω,ξ,ζ,C]
  have sat z : φ.toUnarySchema.denote η z ↔
      ∃ x, M.mem x V ∧ Rsu_entry_d V ω ξ ζ z x ∧ Rd_entry_d x x C := by
    simp only [schema_read,φ,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      rsu_entry_sat_l k,rd_entry0_sat_l Z.1]
    rfl
  haveₛ⟨U,uX,cut⟩ := ja_separation_l Z oa lx vx φ η (by rowₛ)
  suffices U = W from this ▸ uX
  refine Z.1.eq_of_same_members U W fun z => (cut _).trans ((and_congr Iff.rfl (sat _)).trans ⟨?_,?_⟩)
  · rintro ⟨zv',x,_,code,hit⟩
    exact (law zv' code).mp hit
  intro zw
  have valid := high.scope_l Z hw zw
  have zv' := valid.mem_l Z hw tv cv zv
  haveₛ⟨x,code⟩ := valid.encode_l Z hw tv cv iv wi next
  exact ⟨zv',x,(code.scope_l k).2.mem_l Z hw tv cv iv,code,(law zv' code).mpr zw⟩

end YesMetaZFC.SetTheory.InnerModel
