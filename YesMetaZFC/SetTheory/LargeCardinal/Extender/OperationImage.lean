import YesMetaZFC.SetTheory.LargeCardinal.Extender.SectionImage

/-! # 布尔运算、原子和常量沿传递包含向上绝对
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

/-- 布尔运算的全域条件只需补齐目标字母表上的任意有限列。
交、差则完全由原表中的三对条目决定。 -/
theoremₛ Ek_boolean_d.image_l (h : Ek_boolean_d ω d μ E) :
    Ek_boolean_d (e ω) (e d) (e μ) (e E) := by
  have mem {a b : M.Domain} := KP.kp_mem_image_l e ei full (x := a) (a := b)
  constructor
  · intro A X ax all t ft
    haveₛ⟨B,Y,by',rfl,rfl⟩ := image_entry_pull_l k l.1 e ei full ax
    haveₛ⟨n,nw,fn⟩ := ft
    haveₛ⟨s,rfl⟩ := ek_word_pull_l Z e full hw tr cl mc nw fn
    haveₛ⟨m,mw,rfl⟩ := (full _ _).mp nw
    refine mem.mpr (h.1 B Y by' (fun u hu => mem.mp (all _ ?_)) s ⟨m,mw,?_⟩)
    · transferₛ from hu via e using [eg_tuple_delta_l]
    transferₛ from fn via e
  intro X Y T P Q U xp yq tu
  haveₛ⟨A,R,ar,rfl,rfl⟩ := image_entry_pull_l k l.1 e ei full xp
  haveₛ⟨B,S,bs,rfl,rfl⟩ := image_entry_pull_l k l.1 e ei full yq
  haveₛ⟨D,V,dv,rfl,rfl⟩ := image_entry_pull_l k l.1 e ei full tu
  have step := h.2 _ _ _ _ _ _ ar bs dv
  constructor
  · intro cut
    have old := step.1 (by transferₛ from cut via e using [ra_cut_delta_l])
    transferₛ from old via e using [ra_cut_delta_l]
  intro diff
  have old := step.2 (by transferₛ from diff via e reading rd_graph_sat_l)
  transferₛ from old via e reading rd_graph_sat_l

theoremₛ Ek_atom_d.image_l (p : Bool) (h : Ek_atom_d p ω d μ E) :
    Ek_atom_d p (e ω) (e d) (e μ) (e E) := by
  have mem {a b : M.Domain} := KP.kp_mem_image_l e ei full (x := a) (a := b)
  intro n nw i hi r hr A X ax law s fs
  haveₛ⟨m,mw,rfl⟩ := (full _ _).mp nw
  haveₛ⟨j,jm,rfl⟩ := (full _ _).mp hi
  haveₛ⟨q,qm,rfl⟩ := (full _ _).mp hr
  haveₛ⟨B,Y,by',rfl,rfl⟩ := image_entry_pull_l k l.1 e ei full ax
  haveₛ⟨t,rfl⟩ := ek_word_pull_l Z e full hw tr cl mc nw fs
  have read u (fu : Fn0_d m d u) : M.mem u B ↔ Ea_test_d p d j q u := by
    refine mem.symm.trans ((law (e u) (by transferₛ from fu via e)).trans ?_)
    transferₛ via e using [ea_test_delta_l] reading ea_test_sat_l
  refine mem.trans ((h _ mw _ jm _ qm _ _ by' read t (by transferₛ from fs via e)).trans ?_)
  transferₛ via e using [ea_test_delta_l] reading ea_test_sat_l

theoremₛ Ek_constant_d.image_l (h : Ek_constant_d ω d μ E) :
    Ek_constant_d (e ω) (e d) (e μ) (e E) := by
  have mem {a b : M.Domain} := KP.kp_mem_image_l e ei full (x := a) (a := b)
  intro n nw i hi a ad A X ax law s fs
  haveₛ⟨m,mw,rfl⟩ := (full _ _).mp nw
  haveₛ⟨j,jm,rfl⟩ := (full _ _).mp hi
  haveₛ⟨b,bd,rfl⟩ := (full _ _).mp ad
  haveₛ⟨B,Y,by',rfl,rfl⟩ := image_entry_pull_l k l.1 e ei full ax
  haveₛ⟨t,rfl⟩ := ek_word_pull_l Z e full hw tr cl mc nw fs
  have read u (fu : Fn0_d m d u) : M.mem u B ↔ Rd_entry_d j b u := by
    refine mem.symm.trans ((law (e u) (by transferₛ from fu via e)).trans ?_)
    transferₛ via e
  refine mem.trans ((h _ mw _ jm _ bd _ _ by' read t (by transferₛ from fs via e)).trans ?_)
  transferₛ via e

end YesMetaZFC.SetTheory.LargeCardinal
