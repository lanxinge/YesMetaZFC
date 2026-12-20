import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateQuotient
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderReindex

/-! # 在新坐标上读出同一个商点

延长原函数，再沿投影预合成。只在投影值回到旧定义域时要求逐行相同。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {Ξ ω R η L a X Y N r c T S F v δ G ξ ζ p b : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "Rep" => Dj_gap_term_m η X Ξ r
variable (w : Dj_window_d k v L δ N r X Ξ G) (ve : M.mem v η)

defₛ Dj_window_d.term_l (y : Dj_term_m G δ) (w : Dj_window_d k v L δ N r X Ξ G) (ve : M.mem v η) :
    Rep := ⟨v,δ,y.fn,y.pt,ve,w.move,y.index,((w.pool _).mp y.member).2,w.functions _ y.member⟩

/-- 有限赋值逐个取见证，空行与添一行均不使用选择公理。 -/
theoremₛ dj_fin_rows_l {A : Type u} {n : Nat} {P : Fin n → A → Prop}
    (ex : ∀ i, ∃ x, P i x) : ∃ f : Fin n → A, ∀ i, P i (f i) := by
  induction n with
  | zero => exact ⟨Fin.elim0,fun i => i.elim0⟩
  | succ n ih =>
    obtain_dep ⟨x,hx⟩ := ex 0
    obtain_dep ⟨f,hf⟩ := ih (P := fun i => P i.succ) (fun i => ex i.succ)
    exact ⟨Fin.cases x f,Fin.cases hx (fun i => by simpa only [Fin.cases_succ] using hf i)⟩

namespace Dj_gap_quot_d
variable (q : Dj_gap_quot_d k η X Ξ r c T S F)
include q

theoremₛ ext_l (m : Dj_family_d k R η L a X N r Ξ) : Wc_ext_d T S := by
  intro b bt d dt same
  obtain_dep ⟨x,xb⟩ := q.onto b bt
  obtain_dep ⟨y,yd⟩ := q.onto d dt
  apply (q.equal xb yd).mpr
  apply (m.ext_iff_l Z x y).mpr
  intro z
  obtain_dep ⟨u,ut,zu⟩ := q.total z
  exact (q.member zu xb).symm.trans ((same u ut).trans (q.member zu yd))

theoremₛ extensional_l (m) : Extensional (smdl_structure_l I (R := S) q.model.2.1) := by
  refine ⟨fun b d same => Subtype.ext (q.ext_l Z m b.val b.property d.val d.property ?_)⟩
  exact fun u ut => same ⟨u,ut⟩

include w ve

/-- 先扩大定义域，再把坐标移到 ζ。新项与原项对应同一商点。 -/
theoremₛ reindex_l (lv : M.IsLimitOrdinal v) (zd : M.mem ζ δ) {x : Rep}
    (dv : M.mem x.dom v) (proj : Dj_proj_d v r ζ x.pt p) (pre : Dj_relabel_d v X G p)
    (xb : Dj_realize_d F x.fn x.pt b) :
    ∃ g, M.mem g G ∧ Dj_realize_d F g ζ b ∧ ∀ i l, Rd_entry_d i l p → M.mem l x.dom →
      ∀ t, Rd_entry_d i t g → Rd_entry_d l t x.fn := by
  obtain_dep ⟨y,pad⟩ := w.pad_l Z x dv lv
  have yp : Dj_proj_d v r ζ y.pt p := pad.1 ▸ proj
  obtain_dep ⟨g,gg,comp⟩ := pre y.fn y.member
  let z : Dj_term_m G δ := ⟨g,ζ,gg,zd⟩
  have self : (w.term_l Z z ve).pads z := ⟨rfl,fun _ _ h => h⟩
  have same := (w.test_iff_l Z pad self).mpr (w.reindex_eq_l Z (x := y) (y := z) yp comp)
  obtain_dep ⟨d,_,zd'⟩ := q.total (w.term_l Z z ve)
  refine ⟨g,gg,((q.equal xb zd').mpr same).symm ▸ zd',?_⟩
  intro i l il ld t it
  obtain_dep ⟨s,_,ls⟩ := x.graph.2.1 l ld
  have lt := (comp.value_l yp.1 (w.functions _ y.member) il).mp it
  exact (fn0_function_l k (w.functions _ y.member)).1.2 l s t (pad.2 ls) lt ▸ ls

/-- 有限族逐项重标。只需对给定的有限行归纳，不选取全局的代表函数。 -/
theoremₛ args_l {n} (lv zd) {d θ H} (old : Dj_window_d k d L θ N r X Ξ H)
    (de : M.mem d η) (dv : M.mem d v) (it : M.mem ξ θ) (proj : Dj_proj_d v r ζ ξ p) (pre : Dj_relabel_d v X G p)
    (h : Fin n → M.Domain) (hh : ∀ i, M.mem (h i) H) (b : Fin n → M.Domain)
    (rep : ∀ i, Dj_realize_d F (h i) ξ (b i)) :
    ∃ g : Fin n → M.Domain, ∀ j, M.mem (g j) G ∧ Dj_realize_d F (g j) ζ (b j) ∧
      ∀ i l, Rd_entry_d i l p → M.mem l d → ∀ t, Rd_entry_d i t (g j) → Rd_entry_d l t (h j) := by
  let x j := old.term_l Z (⟨h j,ξ,hh j,it⟩ : Dj_term_m H θ) de
  have row j := q.reindex_l Z w ve lv zd (x := x j) dv proj pre (rep j)
  exact dj_fin_rows_l row

end Dj_gap_quot_d
end YesMetaZFC.SetTheory.InnerModel
