import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActivePullMeasure

/-! # 统一求值和最小选值沿逆坍塌交换

大层的最小成功者若存在，就由壳中答复的并取回。比较它与任一
来自小层的成功者，只需保持规范序及前一等级的逐点测试。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Dj_reduced_m
open Definitional.Project Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} {ω η B d X U θ T V W Y P n m l F G F₀ G₀ U₀ Y₀ P₀ : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {h : Dj_marked_m k ω η B d X U θ T V W Y P n} (r : Dj_reduced_m h l)
include r

theoremₛ map_l {A c R} (eq : A = r.D) (s : Spred_d I c r.R A R) :
    Spred_s1map_d I c R h.t.c h.t.R r.e s.1 h.t.model.1 := by
  subst A
  obtain_dep ⟨_,_,_,_,src,dst,f⟩ := r.embedding
  obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 s src
  obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 h.t.model dst
  exact f

variable (u : Ra_measured_m k ω r.β U₀ r.R Y₀ P₀) (eq : u.V = r.D)
include u eq

theoremₛ evaluator_l : Ra_comm_d r.e u.H h.t.H := by
  have f := r.map_l Z eq u.model
  have b := h.t.base_l Z
  have flag := f.sw_flag_l Z u.old u.layer h.t.old h.t.layer u.rank u.order h.t.rank h.t.order
    u.model h.t.model (u.base.zero_l u.zero) (h.t.base.zero_l h.t.zero)
  exact (f.s0_l I).tm_graph_l Z u.model h.t.model (r.trans_l Z) b.trans b.closed
    h.t.base.functions_l.1 flag u.base.unfold_l.2.1 h.t.base.unfold_l.2.1

theoremₛ positive_l {x y p q} (fn : Fn0_d W W F) (fn' : Fn0_d r.R r.R F₀)
    (comm : Ra_comm_d r.e F₀ F) (pq : Rd_entry_d p q r.e) (xy : Rd_entry_d x y r.e) :
    Ra_pos_d r.R F₀ p x ↔ Ra_pos_d W F q y :=
  ((r.map_l Z eq u.model).s0_l I).pos_l k u.model h.t.model (r.trans_l Z) (h.t.base_l Z).trans
    (u.base_l Z).closed (fn0_function_l k fn') (fn0_function_l k fn) comm pq xy

theoremₛ minimum_l (mg : Rd_entry_d m G P) (le : M.mem m n ∨ m = n)
    (fn : Fn0_d W W F) (fn' : Fn0_d r.R r.R F₀) (comm : Ra_comm_d r.e F₀ F)
    (src : Ra_mgraph_d W h.t.L F G) (dst : Ra_mgraph_d r.R u.L F₀ G₀) : Ra_comm_d r.e G₀ G := by
  intro x a y b xa xy ab
  have closed := r.span.2.1
  have ba := closed.lower_l Z h.t h.degree mg le (r.onto.1.1.output_mem_of_pairMember xa) ab
  have m₀ := (r.map_l Z eq u.model).s0_l I
  have pos {z w} (zw : Rd_entry_d z w r.e) := r.positive_l Z u eq fn fn' comm xa zw
  have one v w (vy : M.mem v y) (wy : M.mem w y) : v = w := by
    obtain ⟨vr,hv⟩ := (dst.2 x y xy v).mp vy
    obtain ⟨wr,hw⟩ := (dst.2 x y xy w).mp wy
    exact hv.unique_l k (u.well_l Z) vr wr hw
  have back w (wb : M.mem w b) : ∃ z, M.mem z y ∧ Rd_entry_d z w r.e := by
    obtain ⟨ww,win⟩ := (src.2 a b ab w).mp wb
    have ans : Ra_answer_d W b (Ra_win_d W h.t.L F a) := src.2 _ _ ab
    have single := ans.success_l (fun _ _ => Ra_win_d.unique_l k (h.t.well_l Z)) ww win
    have wa := closed.2.1 .union b b b ba ba ba w (ra_unwrap_l single)
    obtain_dep ⟨z,zr,zw⟩ := r.onto.2 _ wa
    refine ⟨z,(dst.2 x y xy z).mpr ⟨zr,(pos zw).mpr win.1,?_⟩,zw⟩
    intro v vr vz hit
    obtain_dep ⟨p,pw,vp⟩ := m₀.inject.1.2.2 v vr
    have ord := m₀.order_l Z u.old u.layer h.t.old h.t.layer u.rank u.order h.t.rank h.t.order
      u.model h.t.model vp zw
    exact win.2 p pw (ord.mp vz) ((pos vp).mp hit)
  obtain_dep ⟨t,_,yt⟩ := m₀.inject.1.2.2 y (dst.1.bound_l xy).2
  suffices b = t from this.symm ▸ yt
  apply Z.1.eq_of_same_members
  intro w
  rw [m₀.subsingleton_l k u.model h.t.model (r.trans_l Z) (h.t.base_l Z).trans yt one w]
  refine ⟨back w,?_⟩
  rintro ⟨z,zy,zw⟩
  have ok := (pos zw).mp ((dst.2 x y xy z).mp zy).2.1
  obtain_dep ⟨v,vb⟩ := (src.read_l Z (h.t.well_l Z) ab).mpr
    ⟨w,m₀.inject.1.output_mem_of_pairMember zw,ok⟩
  obtain_dep ⟨z',zy',zv⟩ := back v vb
  obtain rfl := one z' z zy' zy
  exact m₀.inject.1.1.2 _ _ _ zv zw ▸ vb

end YesMetaZFC.SetTheory.InnerModel.Dj_reduced_m
