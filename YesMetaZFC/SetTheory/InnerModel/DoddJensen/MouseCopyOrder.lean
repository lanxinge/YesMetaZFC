import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseKeyTransport
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureShift

/-! # 复制图上的序数与有限参数不下降

从最初的嵌入出发，在同长的两列迭代之间取复制图。比较有限序数参数时，
只需在被移动的坐标中取最大者。它的像不可能再是原参数中的坐标。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

theoremₛ Spred_s0map_d.parameter_progress_l {ω X A c R Y B d S j p q}
    (hw : M.IsOmega ω) (sx : Spred_d I c X A R) (sy : Spred_d I d Y B S)
    (f : Spred_s0map_d I c R d S j sx.1 sy.1) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (fin : Finite_d I ω p) (ord : ∀ i, M.mem i p → M.IsOrdinal i) (pq : Rd_entry_d p q j) :
    ¬ Op_lt_d q p := by
  rintro ⟨b, bp, bq, low⟩
  obtainₛ D, moved := ⟪x ∈ p | ¬ rd_entry0_sat_l(x, x, j)⟫
  have dp : M.MemberSubset D p := fun x hx => ((moved x).mp hx).1
  have bd := (moved b).mpr ⟨bp, fun bb => bq ((f.mem_l k sx sy bb pq).mp bp)⟩
  have px := f.inject.1.input_mem_of_pairMember pq
  obtain_dep ⟨δ, od, read⟩ := KP.ordinal_part_l k tx
  have sub : M.MemberSubset D δ := fun x xd => (read x).mpr ⟨tx p px x (dp x xd), ord x (dp x xd)⟩
  obtain_dep ⟨a, ad, top⟩ := ZF.finite_max_l I Z hw od (ZF.finite_subset_l I Z fin dp) sub ⟨b, bd⟩
  obtain ⟨ap, nf⟩ := (moved a).mp ad
  obtain_dep ⟨y, _, ay⟩ := f.inject.1.2.2 a (tx p px a ap)
  have oa := ord a ap
  have oy := (f.ordinal_l k sx sy tx ty ay).mp oa
  have lt := (f.ordinal_progress_l Z sx sy tx ty oa ay).resolve_left (fun eq => nf (eq.symm ▸ ay))
  have by' : M.mem b y := (top b bd).elim (oy.transitive a lt b) (fun eq => eq.symm ▸ lt)
  have yp : M.mem y p := Classical.byContradiction fun n =>
    KP.mem_irrefl_d k y (oy.transitive b by' y (low y ((f.mem_l k sx sy ay pq).mp ap) n))
  have yd := (moved y).mpr ⟨yp, fun yy => nf ((f.inject.2 a y y ay yy).symm ▸ ay)⟩
  exact (top y yd).elim (fun ya => KP.mem_irrefl_d k y (oy.transitive a lt y ya))
    (fun eq => KP.mem_irrefl_d k a (eq ▸ lt))

theoremₛ Dj_history_d.copy_leg_l {a X U b Y V α L Q G K W l q g r w z i f p t a' X' U' c R b' Y' V' d S}
    (s : Dj_history_d k a X U α L Q G K W) (h : Dj_history_d k b Y V α l q g r w)
    (u : M.MemberSubset U X) (v : M.MemberSubset V Y) (emb : Spred_s1_emb_d I X U Y V f)
    (ab : Rd_entry_d a b f) (zero : ∀ j, ¬ M.mem j z) (zp : It_map_d G z i p) (zt : It_map_d g z i t)
    (x : Dj_at_d Q K W i a' X' U' c R) (y : Dj_at_d q r w i b' Y' V' d S) :
    ∃ j, Dj_copy_square_d f p t j ∧ ∃ sx : Spred_d I c X' U' R, ∃ sy : Spred_d I d Y' V' S,
      Spred_s0map_d I c R d S j sx.1 sy.1 := by
  obtain rfl := dj_copy_order_l k (s.elementary_l Z) (h.elementary_l Z)
  obtain_dep ⟨c₀, R₀, d₀, S₀, src, dst, m⟩ := emb
  have mx : Dj_stage_model_d I X U c₀ U R₀ :=
    ⟨⟨fun i hi => ⟨u i hi, hi⟩, fun _ _ hi => hi⟩, src⟩
  have my : Dj_stage_model_d I Y V d₀ V S₀ :=
    ⟨⟨fun i hi => ⟨v i hi, hi⟩, fun _ _ hi => hi⟩, dst⟩
  obtain ⟨hz, hi⟩ := s.diagram.order.bound z i (s.diagram.map_bound_l zp)
  obtain_dep ⟨_, _, so⟩ := s.root_at_l ⟨z, hz⟩ zero
  obtain_dep ⟨_, _, ho⟩ := h.root_at_l ⟨z, hz⟩ zero
  obtain_dep ⟨J, rec'⟩ := dj_copy_record_exists_l Z s h (s.stages _ _ _ _ _ _ so).1
    (h.stages _ _ _ _ _ _ ho).1 mx my (m.s0_l I) ab
  have copy := (dj_copy_check_iff_l Z s h).mp rec'.1
  obtain_dep ⟨k', zk⟩ := (copy.domain z).mp hz
  obtain rfl := rec'.2.1 z k' zk zero
  obtain_dep ⟨j, ij⟩ := (copy.domain i).mp hi
  have sx := (s.trace_model_l Z u x).2
  have sy := (h.trace_model_l Z v y).2
  exact ⟨j, copy.square z i _ j p t zk ij zp zt, sx, sy, by balance [copy.stages (i := i), x.2.2.1, y.2.2.1, (show Rd_entry_d i j J from ij)]⟩

end YesMetaZFC.SetTheory.InnerModel
