import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Predicate
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaCondensation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGenerationBox

/-! # 从逐点生成见证认出正次数商的 Jensen 层
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d P i x y a b r A V n t h H D F : M.Domain}
variable {q p w α m B J L Q U G K : M.Domain}

variable {kind : Ru_kind M}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

variable (u1 : Eu_quot_d k ω c X B R d H P L F G Q Y J b U S kind)
include Z u1

/-- 把生成见证中出现的构造谓词限制到见证容器，核验剩下的有界关系。
这样即便当前语言另外编码了顶行，也能使用老层的生成证书。 -/
theoremₛ Eu_quot_d.cover_l (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d A α X)
    (old : Rs_def_d u1.source.model (n := 2) (fun v => Ra_cut_d A (v 0) (v 1)))
    (marks : Eu_marks_d ω d L F J A V) (xy : M.mem x Y) : Ra_covered_d V Y x := by
  have tr := ja_value_trans_l K lx
  have cl := ja_value_closed_l K oa lx
  have hw := u1.source.omega
  haveₛ⟨p,_,px⟩ := u1.collapse.onto _ xy
  haveₛ⟨a,ax⟩ := u1.source.model.1.2.1
  let Φ := fun w : Fin 3 → M.Domain => Ra_box_d (w 0) (w 2) (w 1)
  have test : Rs_def_d u1.source.model Φ := by
    exact rs_delta_l Z u1.source.model (n := 3) (m := 0) tr ⟨Fin.elim0,fun _ => a⟩ (fun i => i.elim0)
      (ra_box_m (.bound 0) (.bound 2) (.bound 1)) (ra_box_delta_l ..) (by closedₛ)
      (fun _ => ra_box_sat_l k ..)
  have box : Rs_def_d u1.source.model (n := 2) (fun w => Ra_box_d A (w 1) (w 0)) := by
    have cut := old.reindex_l (Fin.cases (1 : Fin 3) (fun _ => 0))
    refine (cut.and_l test).exists_l.congr_l fun w inside => ?_
    constructor
    · rintro ⟨D,_,part,h⟩
      exact (ra_box_local_l (fun _ tw => h.1 _ tw) part).mpr h
    intro h
    haveₛ⟨D,part⟩ := ra_cut_exists_l k A (w 0)
    exact ⟨D,cl.2 _ (inside 0) _ part,part,(ra_box_local_l (fun _ tw => h.1 _ tw) part).mp h⟩
  haveₛ⟨q,y,qy,gen⟩ := u1.choose_l Z (l := 1) (ps := fun _ => p) (v := fun _ => x)
    (fun _ => px) box (fun w inside => by
      haveₛ⟨t,tx,all⟩ := ra_box_uniform_l Z hw oa lx (inside 0)
      exact ⟨t,tx,all _ (.inl rfl)⟩)
  haveₛ⟨r,D,rd,part,cut⟩ := u1.cut_name_l Z marks old cl qy
  let ps : Fin 3 → M.Domain := Fin.cases r (Fin.cases q (fun _ => p))
  let v : Fin 3 → M.Domain := Fin.cases D (Fin.cases y (fun _ => x))
  have vals : ∀ i, Rd_entry_d (ps i) (v i) J := by rowₛ
  have large : Eu_true_d ω d L F ps Φ := by
    refine (Ew_big_d.and_l Z u1.measures hw gen cut).mono_l fun e fe h w eval => ?_
    let left : Fin 2 → M.Domain := Fin.cases (w 1) (fun _ => w 2)
    let right : Fin 2 → M.Domain := Fin.cases (w 0) (fun _ => w 1)
    have src : Ra_box_d A (w 2) (w 1) := h.1 left (Fin.cases (eval 1) (fun _ => eval 2))
    have sub : Ra_cut_d A (w 1) (w 0) := h.2 right (Fin.cases (eval 0) (fun _ => eval 1))
    exact (ra_box_local_l (fun _ tw => src.1 _ tw) sub).mp src
  have dst : Ra_box_d D x y := (u1.read_l Z vals (ra_box_m (.bound 0) (.bound 2) (.bound 1))
    (ra_box_delta_l ..) (by closedₛ) (Φ := Φ) (fun _ => ra_box_sat_l k ..)).mpr large
  exact ra_box_sound_l Z hw u1.collapse.transitive (u1.collapse.function.bound_l qy).2
    ((ra_box_local_l (fun _ tw => dst.1 _ tw) part).mpr dst)

/-- 对指定的源构造谓词取正条件上的迹，并由此重建目标层。 -/
theoremₛ Eu_quot_d.level_of_l (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d A α X)
    (old : Rs_def_d u1.source.model (n := 2) (fun v => Ra_cut_d A (v 0) (v 1))) :
    ∃ V, Eu_marks_d ω d L F J A V ∧ M.MemberSubset V Y ∧ Ra_level_d V Y := by
  have sep := u1.source.separates_l Z u1.measures oa lx old
  haveₛ⟨V,sub,marks⟩ := u1.raw.predicate_l Z u1.source.omega u1.measures sep u1.collapse A
  have cl := u1.amenable_l Z marks old (ja_value_closed_l K oa lx)
  exact ⟨V,marks,sub,ra_covered_level_l Z u1.collapse.transitive cl (fun _ h => u1.cover_l Z oa lx old marks h)⟩

/-- 传递坍塌由其内部可见的层的后继覆盖，故本身是一个 Jensen 层。
这对极限和后继层统一成立，无需对角图共尾。 -/
theoremₛ Eu_quot_d.level_l :
    (∃ A V, Ra_level_d A X ∧ Eu_marks_d ω d L F J A V ∧ M.MemberSubset V Y ∧ Ra_level_d V Y) ∧
      Ra_closed_d U Y := by
  haveₛ⟨A,α,oa,lx,old⟩ := u1.order
  haveₛ⟨V,marks,sub,lev⟩ := u1.level_of_l Z oa lx old
  exact ⟨⟨A,V,⟨α,oa,lx⟩,marks,sub,lev⟩,
    u1.amenable_l Z u1.marks (rs_cut_l Z u1.source.model (ja_value_trans_l K lx)) u1.source.amenable⟩

end YesMetaZFC.SetTheory.LargeCardinal
