import YesMetaZFC.SetTheory.LargeCardinal.Extender.TowerImage
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ProjectionImage

/-! # 有限元反射检验沿传递包含向上绝对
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
variable {ω δ d μ C E A : M.Domain}

variable (hw : N.IsOmega (e ω)) (tr : N.TransitiveSet (e C)) (cl : Rd_closed_d (e C))
include hw tr cl

theoremₛ Ek_reflect_d.image_l (wc : N.mem (e ω) (e C)) (dc : N.mem (e d) (e C))
    (mc : N.mem (e μ) (e C)) (h : Ek_reflect_d ω A d μ C C E) :
    Ek_reflect_d (e ω) (e A) (e d) (e μ) (e C) (e C) (e E) := by
  haveₛ⟨dm,om,table,typed,bool,subst,proj,ord,eq,fix,sec,rel,cnt⟩ := h
  exact ⟨(KP.kp_mem_image_l e ei full).mpr dm,(KP.kp_ord_image_l k l e ei full).mp om,
    table.image_l k l e ei full,typed.image_l k l e ei full,
    bool.image_l k Z e ei full hw tr cl mc,subst.image_l k Z e ei full hw tr cl mc wc,
    proj.image_l k Z e ei full hw tr cl mc,ord.image_l k Z e ei full hw tr cl mc false,
    eq.image_l k Z e ei full hw tr cl mc true,fix.image_l k Z e ei full hw tr cl mc,
    sec.image_l k e ei full Z hw tr cl dc mc,rel.image_l k l e ei full,cnt.image_l k l e ei full⟩

/-- 临界点、任意高的目标以及表全都使用原见证。
外层的检验只量化 C 中的位置串，不需要外部可数闭性。 -/
theoremₛ Ek_check_d.image_l (h : Ek_check_d ω δ C A) :
    Ek_check_d (e ω) (e δ) (e C) (e A) := by
  have mem {a b : M.Domain} := KP.kp_mem_image_l e ei full (x := a) (a := b)
  have cut {d : M.Domain} (cap : ∃ p, M.mem p C ∧ Ra_cut_d A d p) :
      ∃ p, N.mem p (e C) ∧ Ra_cut_d (e A) (e d) p := by
    haveₛ⟨p,pc,r⟩ := cap
    exact ⟨e p,mem.mpr pc,by transferₛ from r via e using [ra_cut_delta_l]⟩
  haveₛ⟨d,dd,wd,cd,cap,rows⟩ := h
  refine ⟨e d,mem.mpr dd,mem.mpr wd,(ek_card_image_l k l e ei full).mp cd,cut cap,?_⟩
  intro x xd
  haveₛ⟨a,ad,rfl⟩ := (full _ _).mp xd
  haveₛ⟨μ,md,am,cm,cap',E,ec,table⟩ := rows a ad
  have dc := mem.mpr cd.1
  exact ⟨e μ,mem.mpr md,mem.mpr am,(ek_card_image_l k l e ei full).mp cm,cut cap',e E,
    mem.mpr ec,table.image_l k Z e ei full hw tr cl (tr _ dc _ (mem.mpr wd)) dc (mem.mpr cm.1)⟩

end YesMetaZFC.SetTheory.LargeCardinal
