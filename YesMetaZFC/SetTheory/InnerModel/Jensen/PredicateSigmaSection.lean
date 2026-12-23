import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaEntry
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProjectumCardinal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalEnumeration

/-! # 一级函数的复合和低层截面
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R d f g P y a b A n h H D v α E B s T σ : M.Domain}
variable {θ K Φ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hs : Spred_d I c X B R) (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (lx : Ja_value_d A α X) (amen : Ra_closed_d B X)
include Z hs hw oa lx amen

/-- 两个一级可定义的总函数相复合，取值仍由一个存在式定义。
图本身在背景中构造，两个原图均可不属于源。 -/
theoremₛ Ra_s1_subset_d.comp_l (dx : M.MemberSubset D X) (ex : M.MemberSubset E X)
    (ff : Fn0_d D E f) (fg : Fn0_d E X g)
    (left : Ra_s1_subset_d I ω c X X f) (right : Ra_s1_subset_d I ω c X X g) :
    ∃ h, Cp0_d D E X f g h ∧ Ra_s1_subset_d I ω c X X h := by
  have tr := ja_value_trans_l K lx
  haveₛ⟨h,comp⟩ := cp0_exists_l k ff fg
  refine ⟨h,comp,rs_graph_l Z hs hw tr dx comp.1 ?_ amen.1⟩
  have a := (left.entry_l Z hs hw oa lx amen).reindex_l (Fin.cases (1 : Fin 3) (fun _ => 0))
  have b := (right.entry_l Z hs hw oa lx amen).reindex_l (Fin.cases (0 : Fin 3) (fun _ => 2))
  refine (a.and_l b).exists_l.congr_l fun v _ => ?_
  change (∃ y, M.mem y X ∧ Rd_entry_d (v 0) y f ∧ Rd_entry_d y (v 1) g) ↔ Rd_entry_d (v 0) (v 1) h
  rw [comp.entry_l ff fg]
  exact ⟨fun ⟨y,_,a,b⟩ => ⟨y,a,b⟩,fun ⟨y,a,b⟩ => ⟨y,ex _ (ff.bound_l a).2,a,b⟩⟩

/-- 先用旧层的编号图把实参送入 d。投射条件只用在这一份 d 上的截面。
因此高参数可在整个结构中变化，低域上的真值集仍在 H 内。 -/
theoremₛ Ra_pr1_d.section_l (lim : M.IsLimitOrdinal θ) (lh : Ja_value_d A θ H)
    (ht : Ra_height_d θ H) (dt : M.mem d θ) (num : Ra_local_size_d d θ H)
    (sub : M.MemberSubset H X) (old : ∀ E, M.mem E X → M.MemberSubset E d → M.mem E H)
    (pr : Ra_pr1_d k ω c X σ) (ds : M.mem d σ)
    (dh : M.mem D H) {Φ : M.Domain → Prop}
    (test : Rs_def_d hs (n := 1) (fun v => Φ (v 0))) :
    ∃ P, M.mem P H ∧ ∀ s, M.mem s P ↔ M.mem s D ∧ Φ s := by
  have tr := ja_value_trans_l K lx
  haveₛ⟨P,defP,read⟩ := Rs_def_d.set_l Z hs hw tr (Φ := Φ) test (tr _ (sub _ dh))
  haveₛ⟨T,f,_,tt,dd,fh,code⟩ := ja_container_l Z hw lim lh ht dt num dh
  have low := ((ht _).mp dt).1
  haveₛ⟨g,gh,inj⟩ := ja_restrict_injection_l Z lim.1 lh fh dh low code (tt _ dd)
  haveₛ⟨E,ex,ed,dec⟩ := pr.image_separation_l Z hw oa lx hs amen ds (tr _ (sub _ low)) (sub _ gh) inj defP
  exact ⟨P,ja_preimage_mem_l Z lim.1 lh gh (old _ ex ed) dec,read⟩

end YesMetaZFC.SetTheory.InnerModel
