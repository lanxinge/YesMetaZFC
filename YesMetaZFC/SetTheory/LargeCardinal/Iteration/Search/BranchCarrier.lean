import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.BranchSuccessor

/-! # 共同载体是良基末模型的实际初段
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d γ f P i x b δ A V H q α β E B : M.Domain}
variable {B' C Q T U W G θ O : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (sel : Itp_selected_parent_d ω α T O G R)
include sel
variable (ordered : Itp_length_order_d O R)
include ordered
variable (branch : It_branch_d α T B) (other : It_branch_d α T B') (ne : B ≠ B')
    (all : Itp_delta_d R δ) (cone : It_cone_d I ω B O G e Y S H)
    (my : Smem_d I e Y S) (ty : M.TransitiveSet Y)
include branch other ne all cone my ty
variable (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
include root lim lx acc
variable (src : It_source_d Z ω e) (view : Itv_branch_d T O G B Y q f)
    (og : M.IsOrdinal γ) (ly : InnerModel.Ja_value_d P γ Y)
include src view og ly
local_alias "kp" => ZF.models_kpi_l Z

/-- 对末模型的实际被动谓词 P，共同载体就是 Jδ[P]。共尾多的稳定点
给出相同的后继层，取并后也包括末模型恰好在 δ 停止的情形。 -/
theoremₛ Itv_common_d.terminal_l (ld : M.IsLimitOrdinal δ) (cof : Itv_unbounded_d ω T O G R δ)
    (accept : Ra_acceptable_d k P γ) (common : Itv_common_d ω T O G R δ C) :
    InnerModel.Ja_value_d P δ C ∧ M.MemberSubset δ γ ∧
      ((δ = γ ∧ C = Y) ∨ (M.mem δ γ ∧ M.mem C Y)) := by
  have level {d V} (sv : Itv_stable_d ω T O G R δ d V) :=
    sv.terminal_level_l CM tree models sel ordered branch other ne all cone my ty
      root lim lx acc src view og ly ld.1 cof accept
  have sub : M.MemberSubset δ γ := by
    intro b bd
    haveₛ⟨d,V,bt,sv⟩ := cof _ bd
    haveₛ⟨θ,_,dt,_,tg,_⟩ := level sv
    exact og.transitive _ (og.transitive _ tg _ dt) _ bt
  haveₛ⟨E,le⟩ := ja_value_exists_l kp P δ
  have eq : C = E := by
    apply Z.1.eq_of_same_members
    intro x
    rw [common,ja_limit_l kp ld le]
    constructor
    · rintro ⟨d,V,sv,small⟩
      haveₛ⟨θ,U,_,td,_,lu,_,read⟩ := level sv
      exact ⟨θ,td,U,lu,(read _).mpr small⟩
    rintro ⟨b,bd,W,lw,xw⟩
    haveₛ⟨d,V,bt,sv⟩ := cof _ bd
    haveₛ⟨θ,U,dt,td,_,lu,_,read⟩ := level sv
    have ot := ld.1.mem td
    exact ⟨d,V,sv,(read _).mp (ja_value_mono_l kp
      (ot.transitive _ (ot.transitive _ dt _ bt)) lw lu _ xw)⟩
  subst E
  refine ⟨le,sub,?_⟩
  rcases KP.ordinal_trichotomy_l k ld.1 og with eq | lt | gt
  · exact .inl ⟨eq,ja_value_unique_l kp (eq ▸ le) ly⟩
  · exact .inr ⟨lt,ja_value_mem_l kp lt le ly⟩
  exact (KP.mem_irrefl_d k γ (sub _ gt)).elim

end YesMetaZFC.SetTheory.LargeCardinal
