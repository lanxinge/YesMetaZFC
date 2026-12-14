import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTraceRank
import YesMetaZFC.SetTheory.InnerModel.Order.Selection

/-! # 小截面与 rud 基中不作无界搜索的运算

只要求输入在旧片段上逐集可读，不要求输入属于旧片段。
有序对与三元组读分量时，用旧的传递容器和它的平方。-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {E a b c t D W : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (cl : Rd_closed_d E) (tr : M.TransitiveSet E)
  (room : ∀ D, M.mem D E → ∃ W, M.mem W E ∧ M.TransitiveSet W ∧ M.mem D W)

section
include cl tr

theoremₛ dj_trace_pair_l (h : Pair_d M t a b) : Dj_local_trace_d E t := by
  intro D de X cut
  have bounded x xx : x = a ∨ x = b := (h x).mp (cut.1 x xx).2
  have small x xx := tr D de x (cut.1 x xx).1
  by_cases xa : M.mem a X
  · by_cases xb : M.mem b X
    · exact cl .pair a b a (small a xa) (small b xb) (small a xa) X fun x =>
        ⟨bounded x, fun u => u.elim (fun p => p.symm ▸ xa) (fun p => p.symm ▸ xb)⟩
    exact cl .pair a a a (small a xa) (small a xa) (small a xa) X fun x =>
      ⟨fun u => (bounded x u).elim Or.inl (fun p => (xb (p ▸ u)).elim),
        fun u => u.elim (fun p => p.symm ▸ xa) (fun p => p.symm ▸ xa)⟩
  by_cases xb : M.mem b X
  · exact cl .pair b b b (small b xb) (small b xb) (small b xb) X fun x =>
      ⟨fun u => (bounded x u).elim (fun p => (xa (p ▸ u)).elim) Or.inr,
        fun u => u.elim (fun p => p.symm ▸ xb) (fun p => p.symm ▸ xb)⟩
  exact cl .diff D D D de de de X fun x =>
    ⟨fun u => (bounded x u).elim (fun p => (xa (p ▸ u)).elim) (fun p => (xb (p ▸ u)).elim),
      fun u => (u.2 u.1).elim⟩

theoremₛ dj_trace_opair_l (h : KPair_d M t a b) : Dj_local_trace_d E t := by
  obtain_dep ⟨_,_,_,_,pair⟩ := h
  exact dj_trace_pair_l cl tr pair

end

include Z cl in
theoremₛ dj_trace_local_l {r : Rd_sym} (h : Rd_fun_d r a b c t)
    (read : ∀ D, M.mem D E → ∃ x y z, M.mem x E ∧ M.mem y E ∧ M.mem z E ∧
      ∀ w, M.mem w D → (Rd_mem_d r a b c w ↔ Rd_mem_d r x y z w)) : Dj_local_trace_d E t := by
  intro D de X cut
  obtain_dep ⟨x,y,z,xe,ye,ze,eq⟩ := read D de
  obtain_dep ⟨B,be,value⟩ := cl.exists_l k r xe ye ze
  apply dj_closed_cut_l Z cl be de
  apply ra_cut_iff_l.mpr
  exact fun w => (ra_cut_iff_l.mp cut w).trans (and_congr_right fun wd =>
    (h w).trans ((eq w wd).trans (value w).symm))

include Z in
theoremₛ Dj_local_trace_d.read_l (g : Dj_local_trace_d E a) (de : M.mem D E) :
    ∃ B, M.mem B E ∧ ∀ x, M.mem x D → (M.mem x a ↔ M.mem x B) := by
  obtain_dep ⟨B,cut⟩ := ra_cut_exists_l k a D
  exact ⟨B,g D de B cut,fun x xd => ⟨cut.2 x xd,fun h => (cut.1 x h).2⟩⟩

include Z cl in
theoremₛ Dj_local_trace_d.square_l (g : Dj_local_trace_d E b) (we : M.mem W E) :
    ∃ B, M.mem B E ∧ ∀ x y, M.mem x W → M.mem y W → (Rd_entry_d x y b ↔ Rd_entry_d x y B) := by
  obtain_dep ⟨P,pe,prod⟩ := ja_prod_l k cl we we
  obtain_dep ⟨B,be,read⟩ := g.read_l Z pe
  refine ⟨B,be,fun x y xw yw => ?_⟩
  exact exists_congr fun p => and_congr_right fun tag => read p ((prod p).mpr ⟨x,xw,y,yw,tag⟩)

variable (ga : Dj_local_trace_d E a) (gb : Dj_local_trace_d E b)
include Z cl ga

include gb in
theoremₛ dj_trace_diff_l (h : Rd_fun_d .diff a b c t) : Dj_local_trace_d E t := by
  apply dj_trace_local_l Z cl h
  intro D de
  obtain_dep ⟨A,ae,ra⟩ := ga.read_l Z de
  obtain_dep ⟨B,be,rb⟩ := gb.read_l Z de
  exact ⟨A,B,A,ae,be,ae,fun w wd => and_congr (ra w wd) (not_congr (rb w wd))⟩

include room

include gb in
theoremₛ dj_trace_prod_l (h : Rd_fun_d .prod a b c t) : Dj_local_trace_d E t := by
  apply dj_trace_local_l Z cl h
  intro D de
  obtain_dep ⟨W,we,tw,dw⟩ := room D de
  obtain_dep ⟨A,ae,ra⟩ := ga.read_l Z we
  obtain_dep ⟨B,be,rb⟩ := gb.read_l Z we
  refine ⟨A,B,A,ae,be,ae,fun w wd => ?_⟩
  constructor
  · rintro ⟨x,y,xa,yb,tag⟩
    obtain ⟨xw,yw⟩ := po_pair_bound_l tw (tw D dw w wd) tag
    exact ⟨x,y,(ra x xw).mp xa,(rb y yw).mp yb,tag⟩
  rintro ⟨x,y,xa,yb,tag⟩
  obtain ⟨xw,yw⟩ := po_pair_bound_l tw (tw D dw w wd) tag
  exact ⟨x,y,(ra x xw).mpr xa,(rb y yw).mpr yb,tag⟩

theoremₛ dj_trace_mem_l (h : Rd_fun_d .mem a b c t) : Dj_local_trace_d E t := by
  apply dj_trace_local_l Z cl h
  intro D de
  obtain_dep ⟨W,we,tw,dw⟩ := room D de
  obtain_dep ⟨A,ae,ra⟩ := ga.read_l Z we
  refine ⟨A,A,A,ae,ae,ae,fun w wd => ?_⟩
  constructor
  · rintro ⟨x,y,xa,ya,xy,tag⟩
    obtain ⟨xw,yw⟩ := po_pair_bound_l tw (tw D dw w wd) tag
    exact ⟨x,y,(ra x xw).mp xa,(ra y yw).mp ya,xy,tag⟩
  rintro ⟨x,y,xa,ya,xy,tag⟩
  obtain ⟨xw,yw⟩ := po_pair_bound_l tw (tw D dw w wd) tag
  exact ⟨x,y,(ra x xw).mpr xa,(ra y yw).mpr ya,xy,tag⟩

include gb

theoremₛ dj_trace_mid_l (h : Rd_fun_d .mid a b c t) : Dj_local_trace_d E t := by
  apply dj_trace_local_l Z cl h
  intro D de
  obtain_dep ⟨W,we,tw,dw⟩ := room D de
  obtain_dep ⟨A,ae,ra⟩ := ga.read_l Z we
  obtain_dep ⟨B,be,rb⟩ := gb.square_l Z cl we
  have bound w (wd : M.mem w D) x y z (tag : Rd_triple_d w x y z) :
      M.mem x W ∧ M.mem y W ∧ M.mem z W := by
    obtain_dep ⟨p,pt,wp⟩ := tag
    obtain ⟨xw,pw⟩ := po_pair_bound_l tw (tw D dw w wd) wp
    exact ⟨xw,po_pair_bound_l tw pw pt⟩
  refine ⟨A,B,A,ae,be,ae,fun w wd => ?_⟩
  constructor
  · rintro ⟨x,y,z,ya,edge,tag⟩
    obtain ⟨xw,yw,zw⟩ := bound w wd x y z tag
    exact ⟨x,y,z,(ra y yw).mp ya,(rb x z xw zw).mp edge,tag⟩
  rintro ⟨x,y,z,ya,edge,tag⟩
  obtain ⟨xw,yw,zw⟩ := bound w wd x y z tag
  exact ⟨x,y,z,(ra y yw).mpr ya,(rb x z xw zw).mpr edge,tag⟩

theoremₛ dj_trace_last_l (h : Rd_fun_d .last a b c t) : Dj_local_trace_d E t := by
  apply dj_trace_local_l Z cl h
  intro D de
  obtain_dep ⟨W,we,tw,dw⟩ := room D de
  obtain_dep ⟨A,ae,ra⟩ := ga.read_l Z we
  obtain_dep ⟨B,be,rb⟩ := gb.square_l Z cl we
  have bound w (wd : M.mem w D) x y z (tag : Rd_triple_d w x y z) :
      M.mem x W ∧ M.mem y W ∧ M.mem z W := by
    obtain_dep ⟨p,pt,wp⟩ := tag
    obtain ⟨xw,pw⟩ := po_pair_bound_l tw (tw D dw w wd) wp
    exact ⟨xw,po_pair_bound_l tw pw pt⟩
  refine ⟨A,B,A,ae,be,ae,fun w wd => ?_⟩
  constructor
  · rintro ⟨x,y,z,ya,edge,tag⟩
    obtain ⟨xw,yw,zw⟩ := bound w wd x y z tag
    exact ⟨x,y,z,(ra z zw).mp ya,(rb x y xw yw).mp edge,tag⟩
  rintro ⟨x,y,z,ya,edge,tag⟩
  obtain ⟨xw,yw,zw⟩ := bound w wd x y z tag
  exact ⟨x,y,z,(ra z zw).mpr ya,(rb x y xw yw).mpr edge,tag⟩

end YesMetaZFC.SetTheory.InnerModel
