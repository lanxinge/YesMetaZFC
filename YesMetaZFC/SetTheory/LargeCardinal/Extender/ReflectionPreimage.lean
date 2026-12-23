import YesMetaZFC.SetTheory.LargeCardinal.Extender.TowerPreimage
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ProjectionPreimage

/-! # 有限元反射检验沿传递包含映射回拉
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
variable {ω d x a b δ A h F q p μ E C : M.Domain}

/-- 收回同一张表。源和目标均取 C，有限列的见证由 C 的有限基闭性提供。 -/
theoremₛ Ek_reflect_d.preimage_l (hw : N.IsOmega (e ω)) (tr : N.TransitiveSet (e C))
    (cl : Rd_closed_d (e C)) (dc : N.mem (e d) (e C))
    (h : Ek_reflect_d (e ω) (e A) (e d) (e μ) (e C) (e C) (e E)) :
    Ek_reflect_d ω A d μ C C E := by
  haveₛ⟨dm,om,table,typed,bool,subst,proj,ord,eq,fix,sec,rel,cnt⟩ := h
  exact ⟨(KP.kp_mem_image_l e ei full).mp dm,(KP.kp_ord_image_l k l e ei full).mpr om,
    table.preimage_l k l e ei full,typed.preimage_l k l e ei full,
    bool.preimage_l k Z e ei full hw tr cl dc,subst.preimage_l k Z e ei full hw tr cl dc,
    proj.preimage_l k Z e ei full hw tr cl dc,ord.preimage_l k Z e ei full hw tr cl dc false,
    eq.preimage_l k Z e ei full hw tr cl dc true,fix.preimage_l k Z e ei full hw tr cl dc,
    sec.preimage_l k l e ei full,rel.preimage_l k l e ei full,cnt.preimage_l k l e ei full⟩

/-- 检验在外部成立，则沿任意传递成员满映射在内部成立。
只使用 C 对有限基运算封闭，未要求内层含整棵树或任一分支。 -/
theoremₛ Ek_check_d.preimage_l (hw : N.IsOmega (e ω)) (tr : N.TransitiveSet (e C))
    (cl : Rd_closed_d (e C)) (check : Ek_check_d (e ω) (e δ) (e C) (e A)) :
    Ek_check_d ω δ C A := by
  have mem {x a : M.Domain} := KP.kp_mem_image_l e ei full (x := x) (a := a)
  have cut {d : M.Domain} (cap : ∃ p, N.mem p (e C) ∧ Ra_cut_d (e A) (e d) p) :
      ∃ p, M.mem p C ∧ Ra_cut_d A d p := by
    haveₛ⟨p,pc,h⟩ := cap
    haveₛ⟨q,qc,rfl⟩ := (full _ _).mp pc
    exact ⟨q,qc,by transferₛ from h via e using [ra_cut_delta_l]⟩
  haveₛ⟨a,ad,wa,ca,cap,rows⟩ := check
  haveₛ⟨d,dd,rfl⟩ := (full _ _).mp ad
  refine ⟨d,dd,mem.mp wa,(ek_card_image_l k l e ei full).mpr ca,cut cap,?_⟩
  intro x xd
  haveₛ⟨b,bd,xb,cb,cap',F,fc,table⟩ := rows _ (mem.mpr xd)
  haveₛ⟨μ,md,rfl⟩ := (full _ _).mp bd
  haveₛ⟨E,ec,rfl⟩ := (full _ _).mp fc
  exact ⟨μ,md,mem.mp xb,(ek_card_image_l k l e ei full).mpr cb,cut cap',
    E,ec,table.preimage_l k Z e ei full hw tr cl ca.1⟩

end YesMetaZFC.SetTheory.LargeCardinal
