import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Rudimentary

/-! # 可定义截面在商中的逐点计算
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d P x y a b r A V n z t h H F q : M.Domain}
variable {p u w B J L Q s T U G K : M.Domain}

variable {kind : Ru_kind M}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

variable (u1 : Eu_quot_d k ω c X B R d H P L F G Q Y J b U S kind)
variable (marks : Eu_marks_d ω d L F J A V)
include Z u1 marks

/-- 同时比较“属于原集合”和“命中谓词”。交集在正条件上的逐点计算
正好给出商中实际的谓词截面。 -/
theoremₛ Eu_quot_d.cut_l (px : Rd_entry_d p x J) (qy : Rd_entry_d q y J)
    (hit : Eu_true_d ω d L F (l := 2) (Fin.cases q (fun _ => p))
      (fun w => Ra_cut_d A (w 1) (w 0))) : Ra_cut_d V x y := by
  haveₛ⟨_,_,oa,lx,old⟩ := u1.order
  have base := u1.measures
  have hw := u1.source.omega
  have sep := u1.source.separates_l Z base oa lx old
  have mem {s t u v} (su : Rd_entry_d s u J) (tv : Rd_entry_d t v J) :=
    (u1.raw.member_l Z hw base sep u1.collapse su tv).trans (ew_cmp_iff_l false)
  have point : Ew_big_d ω d L F fun e => ∀ t u, Ew_value_d d L p e t → Ew_value_d d L q e u →
      Ra_cut_d A t u := Ew_big_d.mono_l hit fun _ _ h t u pt qu =>
    by
      let w : Fin 2 → M.Domain := Fin.cases u fun _ => t
      exact h w (by rowₛ)
  have np := (u1.raw.node _).mp (u1.collapse.function.bound_l px).1
  have nq := (u1.raw.node _).mp (u1.collapse.function.bound_l qy).1
  constructor
  · intro z zy
    haveₛ⟨r,_,rz⟩ := u1.collapse.onto _ (u1.collapse.transitive _ (u1.collapse.function.bound_l qy).2 _ zy)
    have both := ((mem rz qy).mp zy).and_l Z base hw point
    constructor
    · apply (mem rz px).mpr
      refine both.mono_l fun e fe h a t ra pt => ?_
      haveₛ⟨u,_,qu,_⟩ := nq.value_l k fe
      exact ((h.2 t u pt qu).1 a (h.1 _ _ ra qu)).1
    apply (marks _ _ rz).mpr
    apply eu_mark_iff_l.mpr
    refine both.mono_l fun e fe h a ra => ?_
    haveₛ⟨u,_,qu,_⟩ := nq.value_l k fe
    haveₛ⟨t,_,pt,_⟩ := np.value_l k fe
    exact ((h.2 t u pt qu).1 a (h.1 _ _ ra qu)).2
  intro z zx zv
  haveₛ⟨r,_,rz⟩ := u1.collapse.onto _ (u1.collapse.transitive _ (u1.collapse.function.bound_l px).2 _ zx)
  have mark := eu_mark_iff_l.mp ((marks _ _ rz).mp zv)
  have both := (((mem rz px).mp zx).and_l Z base hw mark).and_l Z base hw point
  apply (mem rz qy).mpr
  refine both.mono_l fun e fe h a u ra qu => ?_
  haveₛ⟨t,_,pt,_⟩ := np.value_l k fe
  exact (h.2 t u pt qu).2 a (h.1.1 _ _ ra pt) (h.1.2 a ra)

/-- 可在源语言中定义的截面也能沿商搬运。 -/
theoremₛ Eu_quot_d.cut_name_l
    (def' : Rs_def_d u1.source.model (n := 2) (fun v => Ra_cut_d A (v 0) (v 1)))
    (cl : Ra_closed_d A X) (px : Rd_entry_d p x J) :
    ∃ q y, Rd_entry_d q y J ∧ Ra_cut_d V x y ∧
      Eu_true_d ω d L F (l := 2) (Fin.cases q (fun _ => p))
        (fun w => Ra_cut_d A (w 1) (w 0)) := by
  have swapped := def'.reindex_l (Fin.cases (1 : Fin 2) (fun _ => 0))
  haveₛ⟨q,y,qy,hit⟩ := u1.choose_l Z (l := 1) (ps := fun _ => p) (v := fun _ => x) (fun _ => px) swapped
    (fun w inside => by
      haveₛ⟨T,part⟩ := ra_cut_exists_l k A (w 0)
      exact ⟨T,cl.2 _ (inside 0) _ part,part⟩)
  exact ⟨q,y,qy,u1.cut_l Z marks px qy hit,hit⟩

theoremₛ Eu_quot_d.amenable_l
    (def' : Rs_def_d u1.source.model (n := 2) (fun v => Ra_cut_d A (v 0) (v 1)))
    (cl : Ra_closed_d A X) : Ra_closed_d V Y := by
  refine ⟨u1.rud_l Z,fun x xy y cut => ?_⟩
  haveₛ⟨p,_,px⟩ := u1.collapse.onto _ xy
  haveₛ⟨_,_,qz,part,_⟩ := u1.cut_name_l Z marks def' cl px
  exact ra_cut_unique_l Z.1 part cut ▸ (u1.collapse.function.bound_l qz).2

end YesMetaZFC.SetTheory.LargeCardinal
