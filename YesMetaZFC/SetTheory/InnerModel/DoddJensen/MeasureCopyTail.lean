import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureCopySeed
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureLowRank
import YesMetaZFC.SetTheory.Ideal.ClubReindex

/-! # 对同一迭代的两条尾段取复制图

在共同终点，复制图固定早期阶段的整个迭代像。各尾段旧临界点
按尾段编号成对对应。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {D X U α L Q G K V i j n a A P c R b B W d S r T H e F : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

open Ideal
namespace Dj_history_d
variable (h : Dj_history_d k D X U α L Q G K V) (ux : M.MemberSubset U X)
  (si : Dj_at_d Q K V i a A P c R) (sj : Dj_at_d Q K V j b B W d S)
  (sn : Dj_at_d Q K V n r T H e F) (ij : M.mem i j) (jn : M.mem j n)
include h

/-- 临界点列在正则终点以下有闭无界多个不动点。 -/
theoremₛ fixed_club_l {ω} (hw : M.IsOmega ω) (wn : M.mem ω n)
    (reg : M.IsRegularCardinal I n) (nn : Rd_entry_d n n K) :
    ∃ E, Oc_club_d n E ∧ ∀ i, M.mem i E → Rd_entry_d i i K := by
  have hn := (h.index_domain n).mpr ⟨n, nn⟩
  have sub := h.diagram.order.ordinal.transitive n hn
  have on' := reg.isCardinal.1
  obtainₛ f, res := ⟪K ↾ n⟫ using I
  have fn : M.IsSetFunctionFromTo I f n n := by
    have dom := res.isDomainOf h.index_domain sub
    refine ⟨res.isSetFunction h.index_function, dom, fun m mn => ?_⟩
    obtain_dep ⟨x, mx⟩ := (dom m).mp mn
    exact ⟨x, h.index_lt_l Z mn ((res.2 m x).mp mx).2 nn, mx⟩
  have ff := fn0_of_function_l k fn
  obtain_dep ⟨E, ce, closed⟩ := oc_fn_club_l I Z hw wn reg ff
  refine ⟨E, ce, fun m me => ?_⟩
  obtain ⟨mn, lm, cl⟩ := (closed m).mp me
  obtain_dep ⟨x, xn, mx⟩ := fn.2.2 m mn
  have image := ((res.2 m x).mp mx).2
  rcases on'.compare_eq_l Z.1 mn xn with rfl | lt | gt
  · exact image
  · obtain_dep ⟨q, y, qm, qy, my⟩ := (h.index_limit_l Z lm image m).mp lt
    have ym := cl q y qm ((res.2 q y).mpr ⟨on'.transitive m mn q qm, qy⟩)
    exact (KP.mem_irrefl_d k m ((on'.mem mn).transitive y ym m my)).elim
  · exact (nm_no_drop_l I Z on' fn (fun a b u v ab au bv =>
      h.index_lt_l Z ab ((res.2 a u).mp au).2 ((res.2 b v).mp bv).2) m x mx gt).elim

include ux si sj sn ij jn

theoremₛ copy_tail_l {u v p} (re : Ot_reindex_d I α i α u) (re' : Ot_reindex_d I α j α v)
    (nu : Rd_entry_d n n u) (nv : Rd_entry_d n n v) (ip : It_map_d G i n p) :
    ∃ g, Dj_base_d k r T H r T H g ∧
      (∀ x y, Rd_entry_d x y p → Rd_entry_d y y g) ∧
      ∀ m s t x y, M.mem m n → Rd_entry_d m s u → Rd_entry_d m t v →
        Rd_entry_d s x K → Rd_entry_d t y K → Rd_entry_d x y g := by
  obtain_dep ⟨l, q, f, m, w, s, left⟩ := h.tail_l Z re si
  obtain_dep ⟨l', q', f', m', w', t, right⟩ := h.tail_l Z re' sj
  obtain rfl := dj_copy_order_l k (s.elementary_l Z) (t.elementary_l Z)
  have hi := (h.index_domain i).mpr ⟨a, si.1⟩
  have hj := (h.index_domain j).mpr ⟨b, sj.1⟩
  have hn := (h.index_domain n).mpr ⟨r, sn.1⟩
  obtain_dep ⟨g, leg⟩ := h.map_l hi hj (.inr ij)
  obtain_dep ⟨p', jp⟩ := h.map_l hj hn (.inr jn)
  have src := h.trace_model_l Z ux si
  have dst := h.trace_model_l Z ux sj
  have top := (h.trace_model_l Z ux sn).2
  have h0 := (h.elementary_l Z).arrows i j g c A P R d B W S leg si.2.2.1 sj.2.2.1 src.2 dst.2
  obtain_dep ⟨J, rec⟩ := dj_copy_record_exists_l Z s t (h.stages _ _ _ _ _ _ si).1
    (h.stages _ _ _ _ _ _ sj).1 src dst (h0.s0_l I) (h.critical _ _ _ _ _ leg si.1 sj.1)
  have copy := (dj_copy_check_iff_l Z s t).mp rec.1
  obtainₛ z, zero := ⟪∅[M]⟫
  have zn := (h.diagram.order.ordinal.mem hn).empty_mem_of_nonempty k ⟨j, jn⟩ zero
  have hz := h.diagram.order.ordinal.transitive n hn z zn
  obtain_dep ⟨x, _, zx⟩ := re.inject.1.2.2 z hz
  obtain_dep ⟨y, _, zy⟩ := re'.inject.1.2.2 z hz
  obtain rfl := re.root_l hi zero zx
  obtain rfl := re'.root_l hj zero zy
  obtain_dep ⟨g', zg⟩ := (copy.domain z).mp hz
  obtain rfl := rec.2.1 z g' zg zero
  obtain_dep ⟨k', nk⟩ := (copy.domain n).mp hn
  have square := copy.square z n _ _ p p' zg nk ((left.maps z n i n p zx nu).mpr ip)
    ((right.maps z n j n p' zy nv).mpr jp)
  have s₁ := (left.at_l nu).mpr sn
  have s₂ := (right.at_l nv).mpr sn
  have st := (h.stages _ _ _ _ _ _ sn).1
  obtain_dep ⟨_, _, lev⟩ := st.level
  have base : Dj_base_d k r T H r T H k' := ⟨st.level, ja_value_trans_l K₀ lev,
    ⟨e, F, e, F, top, top, copy.stages n k' e T H F e T H F nk s₁.2.2.1 s₂.2.2.1 top top⟩,
    copy.critical n k' r r nk s₁.1 s₂.1⟩
  refine ⟨k', base, ?_, ?_⟩
  · intro x y xy
    obtain_dep ⟨u', ub, xu⟩ := h0.inject.1.2.2 x ((h.arrow_function_l ip si sn).input_mem_of_pairMember xy)
    obtain_dep ⟨y', _, uy⟩ := (h.arrow_function_l jp sj sn).2.2 u' ub
    obtain rfl := (h.arrow_function_l ip si sn).1.2 x y' y (h.diagram.comp i j n _ _ _ leg jp ip x u' y' xu uy) xy
    exact square x u' y' y' xu xy uy
  · intro v r₁ r₂ x y vn hr hs rx sy
    exact rec.seeds_l Z s t src.2.2.1 dst.2.2.1 nk vn ((left.indices _ _ _ hr).mpr rx)
      ((right.indices _ _ _ hs).mpr sy)

/-- 在同一终点得到共尾自嵌入。它移动第 i 个临界点，固定其下的低秩部分，
并保持两条尾段共同固定的编号所对应的临界点。 -/
theoremₛ tail_action_l {ω L₀ u v} (hw)
    (rk : V_d I a L₀) (left : Ot_reindex_d I α i α u) (right : Ot_reindex_d I α j α v)
    (nu nv) :
    ∃ g, Dj_base_d k r T H r T H g ∧ Ra_cofinal_d T g ∧ Rd_entry_d a b g ∧
      (∀ x, M.mem x A → M.mem x L₀ → Rd_entry_d x x g) ∧
      ∀ m y, M.mem m n → Rd_entry_d m m u → Rd_entry_d m m v →
        Rd_entry_d m y K → Rd_entry_d y y g := by
  have oa := h.diagram.order.ordinal
  have hn := (h.index_domain n).mpr ⟨r, sn.1⟩
  have on' := oa.mem hn
  have it := on'.transitive j jn i ij
  have hi := oa.transitive n hn i it
  have hj := oa.transitive n hn j jn
  obtain_dep ⟨p, ip⟩ := h.map_l hi hn (.inr it)
  obtain_dep ⟨g, base, fix, seeds⟩ := h.copy_tail_l Z ux si sj sn ij jn left right nu nv ip
  obtainₛ z, zero := ⟪∅[M]⟫
  have zn := on'.empty_mem_of_nonempty k ⟨j, jn⟩ zero
  have za := oa.transitive n hn z zn
  obtain_dep ⟨i', _, zi⟩ := left.inject.1.2.2 z za
  obtain_dep ⟨j', _, zj⟩ := right.inject.1.2.2 z za
  obtain rfl := left.root_l hi zero zi
  obtain rfl := right.root_l hj zero zj
  refine ⟨g, base, ?_, seeds z i j a b zn zi zj si.1 sj.1, ?_, ?_⟩
  · intro y yt
    obtain_dep ⟨x, u', xu, yu⟩ := h.cofinal_l Z hw ip si sn y yt
    exact ⟨u', u', fix x u' xu, yu⟩
  · intro x xa xl
    exact fix x x ((h.low_rank_l Z ip si sn (.inr rfl) rk x xl).2 xa)
  · exact fun m y mn mu mv my => seeds m m m y y mn mu mv my my

end Dj_history_d

end YesMetaZFC.SetTheory.InnerModel
