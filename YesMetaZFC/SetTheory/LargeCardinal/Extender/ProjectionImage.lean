import YesMetaZFC.SetTheory.LargeCardinal.Extender.ProjectionPreimage
import YesMetaZFC.SetTheory.LargeCardinal.Extender.OperationImage

/-! # 投影与任意有限代入的向上绝对性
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
variable {ω d μ E C : M.Domain}

variable (hw : N.IsOmega (e ω)) (tr : N.TransitiveSet (e C)) (cl : Rd_closed_d (e C))
    (mc : N.mem (e μ) (e C))
include hw tr cl mc

/-- 投影的见证可按字母界拉回，候选列按它的实际长度拉回。 -/
theoremₛ Ek_projects_d.image_l (h : Ek_projects_d ω d μ E) :
    Ek_projects_d (e ω) (e d) (e μ) (e E) := by
  have mem {a b : M.Domain} := KP.kp_mem_image_l e ei full (x := a) (a := b)
  intro n nw m mw i hi A B X Y nm ax by' ar bp
  haveₛ⟨a,aw,rfl⟩ := (full _ _).mp nw
  haveₛ⟨b,bw,rfl⟩ := (full _ _).mp mw
  haveₛ⟨j,hj,rfl⟩ := (full _ _).mp hi
  haveₛ⟨V,P,vp,rfl,rfl⟩ := image_entry_pull_l k l.1 e ei full ax
  haveₛ⟨W,Q,wq,rfl,rfl⟩ := image_entry_pull_l k l.1 e ei full by'
  have old : Ex_bp_d d a j V W :=
    fun s => mem.symm.trans ((bp (e s)).trans (ek_bp_image_l k Z e ei full).symm)
  have cut := h _ aw _ bw _ hj _ _ _ _ ((image_successor_iff_l k l.1 e ei full).mpr nm)
    vp wq (by transferₛ from ar via e using [eg_arity_delta_l]) old
  intro t
  have read s := mem.trans ((cut s).trans (ek_bp_image_l k Z e ei full))
  constructor
  · intro tq
    haveₛ⟨s,_,rfl⟩ := (full _ _).mp tq
    exact (read s).mp tq
  intro test
  haveₛ⟨s,rfl⟩ := ek_word_pull_l Z e full hw tr cl mc nw test.1
  exact (read s).mpr test

/-- 位置图本身也是有限列，值域是某个有限序数。 -/
theoremₛ Ek_subst_d.image_l (wc : N.mem (e ω) (e C)) (h : Ek_subst_d ω d μ E) :
    Ek_subst_d (e ω) (e d) (e μ) (e E) := by
  have mem {a b : M.Domain} := KP.kp_mem_image_l e ei full (x := a) (a := b)
  intro m mw n nw q A B X Y fq ax by' pre s t fs cp
  haveₛ⟨a,aw,rfl⟩ := (full _ _).mp mw
  haveₛ⟨b,bw,rfl⟩ := (full _ _).mp nw
  haveₛ⟨p,rfl⟩ := ek_word_pull_l Z e full hw tr cl (tr _ wc _ nw) mw fq
  haveₛ⟨V,P,vp,rfl,rfl⟩ := image_entry_pull_l k l.1 e ei full ax
  haveₛ⟨W,Q,wq,rfl,rfl⟩ := image_entry_pull_l k l.1 e ei full by'
  haveₛ⟨u,rfl⟩ := ek_word_pull_l Z e full hw tr cl mc nw fs
  haveₛ⟨v,rfl⟩ := ek_word_pull_l Z e full hw tr cl mc mw cp.1
  have old : Ek_preimage_d a b d p V W := by
    intro x y fx cy
    exact mem.symm.trans ((pre (e x) (e y) (by transferₛ from fx via e)
      (by transferₛ from cy via e)).trans mem)
  have step := h _ aw _ bw p _ _ _ _ (by transferₛ from fq via e) vp wq old
  exact mem.trans ((step u v (by transferₛ from fs via e) (by transferₛ from cp via e)).trans mem.symm)

end YesMetaZFC.SetTheory.LargeCardinal
