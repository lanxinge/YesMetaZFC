import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeSubset
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeRules
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaEntry
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSection

/-! # 单表可定义图与内部坐标复合
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R f g i x y a b A n h D q p u v w α m B : M.Domain}
variable {T U σ K : M.Domain}

variable {interp : kpair_convention_l.Interpretation M} {sX : Spred_d interp c X B R}
variable {m : Nat} {Φ Ψ : (Fin m → M.Domain) → Prop}

/-- 一级约束可以直接放进单表查询的矩阵，无需合并两份理论。 -/
theoremₛ Rs_def_d.guard_l (test : Rs_def_d sX Φ) (body : Rg_def_d sX D σ Ψ) :
    Rg_def_d sX D σ (fun v => Φ v ∧ Ψ v) := by
  haveₛ⟨_,pr,read⟩ := body
  refine ⟨_,(test.reindex_l Fin.succ).and_l pr,fun v inside => ?_⟩
  refine (and_congr Iff.rfl (read v inside)).trans ?_
  simp only [Fin.cases_succ]
  exact ⟨fun ⟨a,w,h,b⟩ => ⟨w,h,a,b⟩,fun ⟨w,h,a,b⟩ => ⟨a,w,h,b⟩⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl
variable (sub : M.MemberSubset σ X)
include sub

theoremₛ Rg_set_d.entry_l (graph : Rg_set_d k ω c X D σ f) :
    Rg_def_d hs D σ (n := 2) (fun v => Rd_entry_d (v 0) (v 1) f) := by
  haveₛ⟨u,ux⟩ := hs.1.2.1
  have tag : Rs_def_d hs (n := 3) (fun v => KPair_d M (v 0) (v 1) (v 2)) :=
    rs_delta_l Z hs (n := 3) (ja_value_trans_l K lx) envₛ[u] (by rowₛ)
      (set! (p i x _) ⟪⌜kpair0_m⌝ₚ(p,i,x)⟫) (kpair0_delta_l ..) (by closedₛ) (fun _ => kpair0_sat_l Z.1 ..)
  have mem := (graph.form_l Z hw oa lx hs cl sub).reindex_l (fun _ => (0 : Fin 3))
  refine (tag.guard_l mem).exists_l.congr_l fun v _ =>
    ⟨fun ⟨p,_,key,pf⟩ => ⟨p,key,pf⟩,?_⟩
  rintro ⟨p,key,pf⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,read⟩ := graph
  exact ⟨p,((read _).mp pf).1,key,pf⟩

omit oa lx cl in
theoremₛ rg_graph_l (tr : M.TransitiveSet X) (cx : Rd_closed_d X) (tx : M.MemberSubset T X)
    (fn : Fn0_d T X f) (entry : Rg_def_d hs D σ (n := 2) (fun v => Rd_entry_d (v 0) (v 1) f)) :
    Rg_set_d k ω c X D σ f := by
  haveₛ⟨u,ux⟩ := hs.1.2.1
  have tag : Rs_def_d hs (n := 3) (fun v => KPair_d M (v 2) (v 0) (v 1)) :=
    rs_delta_l Z hs (n := 3) tr envₛ[u] (by rowₛ) (set! (i x p _) ⟪⌜kpair0_m⌝ₚ(p,i,x)⟫)
      (kpair0_delta_l ..) (by closedₛ) (fun _ => kpair0_sat_l Z.1 ..)
  have def' := (tag.guard_l (entry.reindex_l Fin.castSucc)).exists_l.exists_l
  have fx : M.MemberSubset f X := by
    intro p pf
    obtain ⟨i,it,y,yx,key⟩ := fn.1 _ pf
    exact cx .opair i y i (tx _ it) yx (tx _ it) p (rd_opair_value_l Z.1 key)
  apply Rg_def_d.code_l Z hw hs sub tr cx _ fx
  refine def'.congr_l fun v _ => ?_
  constructor
  · rintro ⟨y,_,i,_,key,q,tag',qf⟩
    have eq : q = v 0 := I.unique tag' key
    exact eq ▸ qf
  intro pf
  haveₛ⟨i,it,y,yx,key⟩ := fn.1 _ pf
  exact ⟨y,yx,i,tx _ it,key,_,key,pf⟩

/-- 先作源内的有限坐标投影，再读任意高次图。 -/
theoremₛ Rg_set_d.comp_l (ux : M.MemberSubset U X) (tx : M.MemberSubset T X)
    (ff : Fn0_d U T f) (fg : Fn0_d T X g) (fx : M.mem f X) (graph : Rg_set_d k ω c X D σ g) :
    ∃ h, Cp0_d U T X f g h ∧ Rg_set_d k ω c X D σ h := by
  have tr := ja_value_trans_l K lx
  haveₛ⟨h,comp⟩ := cp0_exists_l k ff fg
  refine ⟨h,comp,rg_graph_l Z hw hs sub tr cl.1 ux comp.1 ?_⟩
  have a := ((rs_internal_l Z hs hw tr fx).entry_l Z hs hw oa lx cl).reindex_l
    (Fin.cases (1 : Fin 3) (fun _ => 0))
  have b := (graph.entry_l Z hw oa lx hs cl sub).reindex_l (Fin.cases (0 : Fin 3) (fun _ => 2))
  refine (a.guard_l b).exists_l.congr_l fun v _ => ?_
  change (∃ y, M.mem y X ∧ Rd_entry_d (v 0) y f ∧ Rd_entry_d y (v 1) g) ↔ Rd_entry_d (v 0) (v 1) h
  rw [comp.entry_l ff fg]
  exact ⟨fun ⟨y,_,a,b⟩ => ⟨y,a,b⟩,fun ⟨y,a,b⟩ => ⟨y,tx _ (ff.bound_l a).2,a,b⟩⟩

end YesMetaZFC.SetTheory.InnerModel
