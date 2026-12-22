import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTestChoice
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestCoordinates

/-! # 高阶商的比较矩阵和外延性见证 -/

namespace YesMetaZFC.SetTheory.InnerModel.Dj_test_m
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω R η L a X Y N r v D f g : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (h : Dj_test_m k ω R η L a X Y N r)
  (ve : M.mem v η) (pool : ∀ f, M.mem f D ↔ Fn0_d v X f ∧ M.mem f h.Ξ)
include h ve pool

/-- 同一低界内的两个独立坐标。比较式在有序对上求值，下降到 L 后才送入 r。 -/
theoremₛ matrix_l (fd : M.mem f D) (gd : M.mem g D) {φ : Formula 1 2}
    (hd : φ.IsDelta0) (cl : φ.FreeClosed) {P : M.Domain → M.Domain → Prop}
    (read : ∀ ρ : Env M 2, Formula.satisfies ρ φ ↔ P (ρ.bound 0) (ρ.bound 1)) :
    Dj_matrix_in_d v L (Dj_apply_d f g P) := by
  obtain ⟨fn,fa⟩ := (pool f).mp fd
  obtain ⟨gn,ga⟩ := (pool g).mp gd
  obtain_dep ⟨p,px,fp⟩ := h.term_l Z fa
  obtain_dep ⟨q,qx,gq⟩ := h.term_l Z ga
  obtain_dep ⟨t,tx,truth⟩ := h.grade.binary_l Z h.omega h.ordinal h.level
    (ja_value_closed_l K h.ordinal h.level) (ra_order_coherence_l K h.index h.order).2.1 h.model px qx hd cl
  let T := h.T
  letₛ W := ⟪w ∈ (v ×ₖ v as Q) | Ra_pos_d(X,T,t,w)⟫ with cut
  have vl := ((h.height v).mp ve).1
  have wl := h.degree.product_l Z h.omega h.source h.ordinal h.level
    (ja_value_mono_l K h.above h.source h.level) (ja_value_closed_l K h.ordinal h.level)
    (ra_order_coherence_l K h.index h.order).2.1 h.model (h.limit_l Z) h.height vl vl hQ
    h.next.predecessor_mem h.grade (show Ra_test_d X T Q W from ⟨t,tx,cut⟩)
  refine ⟨W,wl,fun i iv j jv => ?_⟩
  obtain_dep ⟨x,_,ix⟩ := fn.2.1 i iv
  obtain_dep ⟨y,_,jy⟩ := gn.2.1 j jv
  have val w (pair : KPair_d M w i j) : M.mem w W ↔ Dj_apply_d f g P i j := by
    have wq := (hQ w).mpr ⟨i,iv,j,jv,pair⟩
    exact ((cut w).trans (and_iff_right wq)).trans
      (((truth pair (fp i x ix) (gq j y jy)).trans (read _)).trans (dj_apply_iff_l fn gn ix jy P).symm)
  obtain_dep ⟨w,tag⟩ := I.total i j
  exact ⟨fun ⟨z,pair,zw⟩ => (val z pair).mp zw,fun yes => ⟨w,tag,(val w tag).mpr yes⟩⟩

omit ve pool in
/-- 更换同一坐标系统上的函数族。低表映射、坐标的非空性和共同投影保持不变。 -/
theoremₛ family_l : Dj_family_d k R η L a X N r h.Ξ := by
  have frame := h.toDj_gap_map_d.family_l Z
  refine ⟨frame.toRa_delta_map_d,frame.ordinal,frame.level,frame.limit,frame.raise,frame.low,
    frame.closed,frame.inside,fun _ _ => h.admit_l Z,?_⟩
  intro v hv lv
  obtain_dep ⟨δ,_,base⟩ := frame.window hv lv
  obtain_dep ⟨D,read⟩ := h.pool_l Z v
  have eq f g (fd : M.mem f D) (gd : M.mem g D) : Dj_matrix_in_d v L (Dj_apply_d f g Eq) :=
    h.matrix_l Z hv read fd gd (φ := Formula.extensionalEq (.bound 0) (.bound 1)) (.atom ..)
      ((Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩)
      (fun ρ => Formula.satisfies_extensionalEq_iff_eq Z.1 ρ (.bound 0) (.bound 1))
  have mem f g (fd : M.mem f D) (gd : M.mem g D) : Dj_matrix_in_d v L (Dj_apply_d f g M.mem) :=
    h.matrix_l Z hv read fd gd (φ := .mem (.bound 0) (.bound 1)) (.mem ..)
      ⟨rfl,rfl⟩ (fun _ => Iff.rfl)
  have ext : Dj_ext_d k v L δ δ N r X D :=
    ⟨base.toDj_frame_d,base.sub,base.ne,base.joint,fun f fd => ((read f).mp fd).1,eq,mem⟩
  have pick : Dj_pick_d v X L D := fun {_} f fd _ => h.choose_l Z hv read f fd
  have fn f fd := ((read f).mp fd).1
  have tr := (h.base_l Z).trans
  exact ⟨δ,D,ext,read,fun _ _ => h.pad_l Z hv read,ext.joint_project_l Z (h.project_l Z hv read),
    pick.distinguish_l Z tr fn,pick.choice_l tr fn fun {_} f fd _ => h.trace_l Z hv read f fd⟩

end YesMetaZFC.SetTheory.InnerModel.Dj_test_m
