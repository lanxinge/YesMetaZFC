import YesMetaZFC.SetTheory.LargeCardinal.Extender.OperationPreimage
import YesMetaZFC.SetTheory.LargeCardinal.Extender.TableImage

/-! # 两类有限元截面的向上绝对性
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable (k : M.Models KP) (l : N.Models KP)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
include k l ei full
variable {ω d μ A E X C : M.Domain}

private theoremₛ Ek_restrict_d.image_l (h : Ek_restrict_d ω d A X) :
    Ek_restrict_d (e ω) (e d) (e A) (e X) := by
  have mem {a b : M.Domain} := KP.kp_mem_image_l e ei full (x := a) (a := b)
  intro t
  have read s : N.mem (e s) (e X) ↔ Eg_tuple_d (e ω) (e d) (e s) ∧ N.mem (e s) (e A) :=
    mem.trans ((h s).trans (and_congr (by transferₛ via e using [eg_tuple_delta_l]) mem.symm))
  constructor
  · intro tx
    haveₛ⟨s,_,rfl⟩ := (full _ _).mp tx
    exact (read s).mp tx
  intro r
  haveₛ⟨s,_,rfl⟩ := (full _ _).mp r.2
  exact (read s).mpr r

theoremₛ Ek_relation_d.image_l (h : Ek_relation_d ω A d μ E) :
    Ek_relation_d (e ω) (e A) (e d) (e μ) (e E) := by
  haveₛ⟨X,Y,xy,src,dst⟩ := h
  exact ⟨e X,e Y,KP.kp_edge_image_l k l e ei full xy,
    src.image_l k l e ei full,dst.image_l k l e ei full⟩

omit l
variable (Z : N.Models ZF) (hw : N.IsOmega (e ω)) (tr : N.TransitiveSet (e C))
    (cl : Rd_closed_d (e C))
include Z hw tr cl

/-- 对序数截面，列本身不必属于 A。它的有限长度与字母界确保列在 C 中。 -/
private theoremₛ Ek_mark_d.image_l (dc : N.mem (e d) (e C)) (h : Ek_mark_d ω d A X) :
    Ek_mark_d (e ω) (e d) (e A) (e X) := by
  have mem {a b : M.Domain} := KP.kp_mem_image_l e ei full (x := a) (a := b)
  intro t
  constructor
  · intro tx
    haveₛ⟨s,sx,rfl⟩ := (full _ _).mp tx
    haveₛ⟨n,nw,fd,fa⟩ := (h _).mp sx
    exact ⟨e n,mem.mpr nw,by transferₛ from fd via e,by transferₛ from fa via e⟩
  rintro ⟨b,bw,fd,fa⟩
  haveₛ⟨s,rfl⟩ := ek_word_pull_l Z e full hw tr cl dc bw fd
  haveₛ⟨n,nw,rfl⟩ := (full _ _).mp bw
  exact mem.mpr ((h _).mpr ⟨n,nw,by transferₛ from fd via e,by transferₛ from fa via e⟩)

theoremₛ Ek_section_d.image_l (dc : N.mem (e d) (e C)) (mc : N.mem (e μ) (e C))
    (h : Ek_section_d ω A d μ E) : Ek_section_d (e ω) (e A) (e d) (e μ) (e E) := by
  haveₛ⟨X,Y,xy,src,dst⟩ := h
  exact ⟨e X,e Y,KP.kp_edge_image_l k (ZF.modelsKP Z) e ei full xy,
    src.image_l k e ei full Z hw tr cl dc,dst.image_l k e ei full Z hw tr cl mc⟩

end YesMetaZFC.SetTheory.LargeCardinal
