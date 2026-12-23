import YesMetaZFC.SetTheory.LargeCardinal.Extender.TablePreimage

/-! # 有限元表的布尔运算和固定坐标回拉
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
variable {ω X Y d f i x a b r A n t h D p u μ E B C s : M.Domain}
variable {T : M.Domain}

variable (hw : N.IsOmega (e ω)) (tr : N.TransitiveSet (e C)) (cl : Rd_closed_d (e C))
    (dc : N.mem (e d) (e C))
include hw tr cl dc

omit k ei in
/-- 用外部传递闭层包含的全部有限列，填满内部全称量词的范围。
长度只要求属于外部的 ω，不要求两边的自然数在元理论中标准。 -/
theoremₛ ek_word_pull_l {b t : N.Domain} (bw : N.mem b (e ω)) (ft : Fn0_d b (e d) t) :
    ∃ s, e s = t := by
  have tc := rd_finite_seq_mem_l Z hw cl dc bw (fn0_function_l l (ft.mono_target_l (tr _ dc)))
  exact ((full _ _).mp tc).imp fun _ h => h.2

theoremₛ Ek_boolean_d.preimage_l (h : Ek_boolean_d (e ω) (e d) (e μ) (e E)) :
    Ek_boolean_d ω d μ E := by
  have mem {x a : M.Domain} := KP.kp_mem_image_l e ei full (x := x) (a := a)
  constructor
  · intro A X ax all t ft
    have up : ∀ s, Eg_tuple_d (e ω) (e d) s → N.mem s (e A) := by
      intro s fs
      haveₛ⟨n,nw,f⟩ := fs
      haveₛ⟨r,rw,rfl⟩ := (full _ _).mp nw
      haveₛ⟨u,rfl⟩ := ek_word_pull_l Z e full hw tr cl dc (mem.mpr rw) f
      exact mem.mpr (all _ ⟨r,rw,by transferₛ from f via e⟩)
    exact mem.mp (h.1 _ _ (KP.kp_edge_image_l k l e ei full ax) up _
      (by transferₛ from ft via e using [eg_tuple_delta_l]))
  intro A B D X Y T ax by' dt
  have step := h.2 _ _ _ _ _ _ (KP.kp_edge_image_l k l e ei full ax)
    (KP.kp_edge_image_l k l e ei full by') (KP.kp_edge_image_l k l e ei full dt)
  constructor
  · intro cut
    have new := step.1 (by transferₛ from cut via e using [ra_cut_delta_l])
    transferₛ from new via e using [ra_cut_delta_l]
  intro diff
  have new := step.2 (by transferₛ from diff via e reading rd_graph_sat_l)
  transferₛ from new via e reading rd_graph_sat_l

theoremₛ Ek_atom_d.preimage_l (p : Bool) (h : Ek_atom_d p (e ω) (e d) (e μ) (e E)) :
    Ek_atom_d p ω d μ E := by
  have mem {x a : M.Domain} := KP.kp_mem_image_l e ei full (x := x) (a := a)
  intro n nw i hi r hr A X ax law s fs
  have up := h _ (mem.mpr nw) _ (mem.mpr hi) _ (mem.mpr hr) _ _ (KP.kp_edge_image_l k l e ei full ax)
  have read : ∀ t, Fn0_d (e n) (e d) t → (N.mem t (e A) ↔ Ea_test_d p (e d) (e i) (e r) t) := by
    intro t ft
    haveₛ⟨u,rfl⟩ := ek_word_pull_l Z e full hw tr cl dc (mem.mpr nw) ft
    refine mem.trans ((law u (by transferₛ from ft via e)).trans ?_)
    transferₛ via e using [ea_test_delta_l] reading ea_test_sat_l
  refine mem.symm.trans ((up read (e s) (by transferₛ from fs via e)).trans ?_)
  transferₛ via e using [ea_test_delta_l] reading ea_test_sat_l

theoremₛ Ek_constant_d.preimage_l (h : Ek_constant_d (e ω) (e d) (e μ) (e E)) :
    Ek_constant_d ω d μ E := by
  have mem {x a : M.Domain} := KP.kp_mem_image_l e ei full (x := x) (a := a)
  intro n nw i hi a ad A X ax law s fs
  have up := h _ (mem.mpr nw) _ (mem.mpr hi) _ (mem.mpr ad) _ _ (KP.kp_edge_image_l k l e ei full ax)
  have read : ∀ t, Fn0_d (e n) (e d) t → (N.mem t (e A) ↔ Rd_entry_d (e i) (e a) t) := by
    intro t ft
    haveₛ⟨u,rfl⟩ := ek_word_pull_l Z e full hw tr cl dc (mem.mpr nw) ft
    refine mem.trans ((law u (by transferₛ from ft via e)).trans ?_)
    transferₛ via e
  refine mem.symm.trans ((up read (e s) (by transferₛ from fs via e)).trans ?_)
  transferₛ via e

end YesMetaZFC.SetTheory.LargeCardinal
