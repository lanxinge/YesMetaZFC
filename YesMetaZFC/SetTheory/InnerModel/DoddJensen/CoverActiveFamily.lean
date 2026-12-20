import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveChoice

/-! # 正等级活动缺口的提升代表族

低平方投影取自 W，重标在程序内完成。送给壳映射 j 的只有低表。
无需把壳中任意一张函数图放进 W。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ κ δ η τ B j A S s d U W Y P N : M.Domain} {Φ : List Lr_formula}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
variable (h : Dj_active_m k ω η B d U W Y P)
local_alias "t" => h.toRa_measured_m
include h

namespace Dj_active_m

/-- 把旧低表本身作定义域，处处成功的程序将其原样读出。 -/
theoremₛ readable_l : Dj_readable_d η W B := by
  obtain_dep ⟨_,_,zw⟩ := h.omega.1.1
  obtain_dep ⟨F,mf,p,pw,yes⟩ := (h.toRa_measured_m.constant_l Z (h.prev_l Z) h.index).test_l Z t
  intro v ve x xw small
  refine h.degree.low_l h.succ.predecessor_mem ve xw small mf ⟨p,pw,?_⟩
  intro i
  exact ⟨fun ix => ⟨ix,(yes i ((h.toRa_measured_m.base_l Z).trans _ xw i ix)).mpr ⟨_,zw⟩⟩,And.left⟩

theoremₛ family_l (g : Dj_mouse_hull_d k ω μ δ κ τ η B j A S s Φ) :
    ∃ N, Dj_family_d k h.V η B h.a W N j h.Ξ := by
  have known := h.readable_l Z
  obtain_dep ⟨N,b⟩ := g.family_l Z h.omega h.low h.old h.layer known
  refine ⟨N,b.toRa_delta_map_d,b.ordinal,b.level,b.limit,b.raise,b.low,b.closed,h.low,
    fun _ _ => h.admit_l Z,?_⟩
  intro v ve lv
  obtain_dep ⟨e,_,base⟩ := b.window ve lv
  obtain_dep ⟨D,pool⟩ := h.pool_l Z v
  have host : Dj_host_d v W := ⟨h.low v ve,h.V,h.a,h.old,h.layer⟩
  have project := host.joint_l Z (fun x => known v ve x) h.omega lv base.toDj_frame_d (h.project_l Z ve pool)
  have eq f g (fd : M.mem f D) (gd : M.mem g D) : Dj_matrix_in_d v B (Dj_apply_d f g Eq) :=
    h.matrix_l Z ve pool fd gd (φ := Formula.extensionalEq (.bound 1) .newest) (.atom ..)
      ((Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩)
      (fun ρ => Formula.satisfies_extensionalEq_iff_eq Z.1 ρ (.bound 1) .newest)
  have mem f g (fd : M.mem f D) (gd : M.mem g D) : Dj_matrix_in_d v B (Dj_apply_d f g M.mem) :=
    h.matrix_l Z ve pool fd gd (φ := .mem (.bound 1) .newest) (.mem ..) ⟨rfl,rfl⟩ (fun _ => Iff.rfl)
  have fn f fd := ((pool f).mp fd).1
  have ext : Dj_ext_d k v B e e N j W D := ⟨base.toDj_frame_d,base.sub,base.ne,base.joint,fn,eq,mem⟩
  have pick : Dj_pick_d v W B D := h.pick_l Z ve pool
  have tr := (h.toRa_measured_m.base_l Z).trans
  exact ⟨e,D,ext,pool,fun _ _ => h.pad_l Z ve pool lv.1,project,pick.distinguish_l Z tr fn,
    pick.choice_l tr fn fun {_} f fd _ => h.trace_l Z ve pool f fd⟩

end Dj_active_m
end YesMetaZFC.SetTheory.InnerModel
