import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeOperations

/-! # 本级任意二元定义的实际关系图 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R d g x A F p α B K v y n w : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl

/-- 带参的本级二元定义在整个 X 上有一张实际关系图。
既允许同一自变量有多个值，也保留无值的点。 -/
theoremₛ Ru_ready_d.pairs_l {g : Ru_kind M} (support : Ru_ready_d k ω c X d g)
    {Φ : M.Domain → M.Domain → Prop}
    (test : Ru_def_d hs g (n := 2) (fun v => Φ (v 0) (v 1))) :
    ∃ F, Ru_graph_d k ω c X g F ∧ ∀ x y,
      Rd_entry_d x y F ↔ M.mem x X ∧ M.mem y X ∧ Φ x y := by
  have tr := ja_value_trans_l K lx
  have rules := support.rules_l Z hw oa lx hs cl
  haveₛ⟨w,wx⟩ := hs.1.2.1
  have tag : Rs_def_d hs (n := 3) (fun v => KPair_d M (v 2) (v 0) (v 1)) :=
    rs_delta_l Z hs (n := 3) tr envₛ[w] (by rowₛ)
      (set! (x y p _) ⟪⌜kpair0_m⌝ₚ(p,x,y)⟫) (kpair0_delta_l ..) (by closedₛ)
      (fun _ => kpair0_sat_l Z.1 ..)
  let rel := fun p => ∃ y, M.mem y X ∧ ∃ x, M.mem x X ∧ KPair_d M p x y ∧ Φ x y
  have body := rules.conj (support.first_l Z hw oa lx hs tag) (rules.rename test Fin.castSucc)
  have def' : Ru_def_d hs g (n := 1) (fun v => rel (v 0)) := rules.ex (rules.ex body)
  haveₛ⟨F,graph,read⟩ := support.collect_l Z hw oa lx hs def' (Φ := rel)
  refine ⟨F,graph,fun x y => ⟨?_,?_⟩⟩
  · rintro ⟨p,xy,pf⟩
    haveₛ⟨_,_,yx,_,xx,pair,yes⟩ := (read _).mp pf
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair xy
    exact ⟨xx,yx,yes⟩
  rintro ⟨xx,yx,yes⟩
  haveₛ⟨p,px,xy⟩ := cl.1.pair_l k xx yx
  exact ⟨p,xy,(read _).mpr ⟨px,y,yx,x,xx,xy,yes⟩⟩

end YesMetaZFC.SetTheory.InnerModel
