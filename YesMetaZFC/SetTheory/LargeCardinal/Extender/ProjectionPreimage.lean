import YesMetaZFC.SetTheory.LargeCardinal.Extender.OperationPreimage

/-! # 传递模型之间的有界投影与坐标代入
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable (k : M.Models KP) (Z : N.Models ZF)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
local_alias "l" => ZF.modelsKP Z
include k Z ei full
variable {ω X Y d i x y a b A n t h q u v μ E B C s : M.Domain}
variable {m : M.Domain}

/-- 投影的量词虽然按无界存在书写，实际见证是原字母表的元素。 -/
theoremₛ ek_bp_image_l :
    (Fn0_d n d s ∧ ∃ x, Ex_bp_at_d d n i A s x) ↔
    (Fn0_d (e n) (e d) (e s) ∧ ∃ y, Ex_bp_at_d (e d) (e n) (e i) (e A) (e s) y) := by
  have delta {b} (d n i A s x : Term b) : (ex_bp_at_m d n i A s x).IsDelta0 :=
    .conj (.mem ..) (.existsMem _ (.conj (.atom ..)
      (.conj (rd_entry0_delta_l ..) (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..))))))
  refine and_congr (by transferₛ via e) ?_
  constructor
  · rintro ⟨x,h⟩
    exact ⟨e x,by transferₛ from h via e using [delta] reading ex_bp_at_sat_l⟩
  rintro ⟨y,h⟩
  haveₛ⟨x,_,rfl⟩ := (full _ _).mp h.1
  exact ⟨x,by transferₛ from h via e using [delta] reading ex_bp_at_sat_l⟩

variable (hw : N.IsOmega (e ω)) (tr : N.TransitiveSet (e C)) (cl : Rd_closed_d (e C))
    (dc : N.mem (e d) (e C))
include hw tr cl dc

/-- 先在全部原列上证投影公式，再用闭层拉回任意满足右端的外部列。
像端只需在给定的原列上读取结果。 -/
theoremₛ Ek_projects_d.preimage_l (h : Ek_projects_d (e ω) (e d) (e μ) (e E)) :
    Ek_projects_d ω d μ E := by
  have mem {x a : M.Domain} := KP.kp_mem_image_l e ei full (x := x) (a := a)
  intro n nw m mw i hi A B X Y nm ax by' ar bp
  have up : Ex_bp_d (e d) (e n) (e i) (e A) (e B) := by
    intro t
    have read u := mem.trans ((bp u).trans (ek_bp_image_l k Z e ei full))
    constructor
    · intro tb
      haveₛ⟨u,_,rfl⟩ := (full _ _).mp tb
      exact (read u).mp tb
    intro test
    haveₛ⟨u,rfl⟩ := ek_word_pull_l Z e full hw tr cl dc (mem.mpr nw) test.1
    exact (read u).mpr test
  have img := h _ (mem.mpr nw) _ (mem.mpr mw) _ (mem.mpr hi) _ _ _ _
    ((image_successor_iff_l k l.1 e ei full).mp nm) (KP.kp_edge_image_l k l e ei full ax)
    (KP.kp_edge_image_l k l e ei full by') (by transferₛ from ar via e using [eg_arity_delta_l]) up
  exact fun s => mem.symm.trans ((img (e s)).trans (ek_bp_image_l k Z e ei full).symm)

/-- 对代入式，原列和按位置图重排后的列都由同一闭层拉回。 -/
theoremₛ Ek_subst_d.preimage_l (h : Ek_subst_d (e ω) (e d) (e μ) (e E)) :
    Ek_subst_d ω d μ E := by
  have mem {x a : M.Domain} := KP.kp_mem_image_l e ei full (x := x) (a := a)
  intro m mw n nw q A B X Y fq ax by' pre s t fs cp
  have inv : Ek_preimage_d (e m) (e n) (e d) (e q) (e A) (e B) := by
    intro u v fu cv
    haveₛ⟨x,rfl⟩ := ek_word_pull_l Z e full hw tr cl dc (mem.mpr nw) fu
    haveₛ⟨y,rfl⟩ := ek_word_pull_l Z e full hw tr cl dc (mem.mpr mw) cv.1
    exact mem.trans ((pre x y (by transferₛ from fu via e) (by transferₛ from cv via e)).trans mem.symm)
  have read := h _ (mem.mpr mw) _ (mem.mpr nw) (e q) _ _ _ _ (by transferₛ from fq via e)
    (KP.kp_edge_image_l k l e ei full ax) (KP.kp_edge_image_l k l e ei full by') inv
  exact mem.symm.trans ((read (e s) (e t) (by transferₛ from fs via e) (by transferₛ from cp via e)).trans mem)

end YesMetaZFC.SetTheory.LargeCardinal
