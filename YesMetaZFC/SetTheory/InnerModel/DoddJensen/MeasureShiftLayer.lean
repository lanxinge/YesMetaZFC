import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureShiftTerms
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ShiftSurvival

/-! # 正则终点的整套有限支撑移位
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X U α L Q G K V o c R δ Y W d T j N B : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
open Ideal

namespace Dj_history_d
variable (h : Dj_history_d k κ X U α L Q G K V)
  (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x o)
  (so : Dj_at_d Q K V o κ X U c R) (top : Dj_at_d Q K V δ δ Y W d T)
  (oj : It_map_d G o δ j)
include h top

include hw zero so oj

/-- 用有界函数空间收集全部复制图，无须在外部为每个移位选择一个代表。 -/
theoremₛ shift_layer_l (ux : M.MemberSubset U X) (suc : M.SuccessorOf α δ) (wd : M.mem ω δ)
    (reg : M.IsRegularCardinal I δ) :
    ∃ H S, Fs_layer_d k ω δ Y H S ∧ ∀ ⦃i l f g⦄, Ot_shift_d I δ i l f → Rd_entry_d f g H →
      Dj_base_d k δ Y W δ Y W g ∧ ∀ x y, Rd_entry_d x y j → Rd_entry_d y y g := by
  obtain_dep ⟨N,fn,rn⟩ := h.indices_l Z top
  have map := h.arrow_function_l oj so top
  obtainₛ B, ran := ⟪ranₛ(j)⟫ via map
  obtainₛ P, dp := ⟪δ ⟶ δ⟫ using I
  obtainₛ D, dy := ⟪Y ⟶ Y⟫ using I
  obtainₛ A, join := ⟪P ∪ D⟫
  obtainₛ H, _rh, read := ⟪f,g ∈ A | Dj_seed_shift_d(δ,Y,W,B,N,f,g)⟫ using I
  obtain_dep ⟨S,code⟩ := fs_support_graph_l Z hw δ Y N B
  have wy := (h.trace_model_l Z ux top).2.2.1
  have st := (h.stages _ _ _ _ _ _ top).1
  have wb : M.MemberSubset ω B := fun n nw =>
    (ran n).mpr ⟨n,h.fixed_l Z oj so.1 (hw.subset_limitOrdinal k (h.stages _ _ _ _ _ _ so).1.limit_l n nw)⟩
  have shifts {f g} (fg : Rd_entry_d f g H) : Dj_seed_shift_d k δ Y W B N f g := ((read f g).mp fg).2.2
  have system : Fs_system_d k ω δ Y H S := by
    refine ⟨fun x xy => (h.term_l Z hw zero so top oj rn ran xy).imp fun _ q => (code _ _).mpr q,
      fun {_ _} xp => ((code _ _).mp xp).bounds_l Z hw, ?_, ?_⟩
    · intro i l f s
      obtain_dep ⟨g,move⟩ := h.seed_shift_l Z zero so top oj ux suc reg rn ran s
      exact ⟨g,(read f g).mpr ⟨(join f).mpr (.inl ((dp f).mpr (s.map_l I))),
        (join g).mpr (.inr ((dy g).mpr ((move.base_l Z st wy).inject_l Z).1)),move⟩⟩
    · exact fun {_ _ _ _} s fg => (shifts fg).action_l Z st wy hw wb fn s code
  obtain_dep ⟨E,ce,fix⟩ := h.fixed_club_l Z hw wd reg top.1
  have atE x (xe : M.mem x E) : Rd_entry_d x x N := (rn.2 x x).mpr ⟨ce.1.1 x xe,fix x xe⟩
  obtain_dep ⟨_, oa, ly⟩ := st.level
  refine ⟨H,S,⟨system,ja_value_trans_l (ZF.models_kpi_l Z) ly,?_,st.index,?_,E,ce,?_⟩,?_⟩
  · intro x y z xy yy pair
    exact (ja_value_closed_l (ZF.models_kpi_l Z) oa ly).1 .opair x y x xy yy xy z (rd_opair_value_l Z.1 pair)
  · intro _ _ _ _ _ fg φ dp cp
    exact ((shifts fg).base_l Z st wy).delta_l Z dp cp
  · intro _ _ _ _ _ fg x y xe ye xy
    exact (shifts fg).2.2.2 x y x y xy (atE x xe) (atE y ye)
  · intro _ _ _ _ _ fg
    exact ⟨(shifts fg).base_l Z st wy,fun x y xy => (shifts fg).2.2.1 y ((ran y).mpr ⟨x,xy⟩)⟩

end Dj_history_d

theoremₛ Dj_iterate_d.shift_l (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal I δ)
    (ux : M.MemberSubset U X) (p : Dj_iterate_d k κ X U δ δ Y W) :
    ∃ j H S, Dj_leg_d k κ X U δ Y W j ∧ Fs_layer_d k ω δ Y H S ∧
      ∀ ⦃i l f g⦄, Ot_shift_d I δ i l f → Rd_entry_d f g H →
        Dj_base_d k δ Y W δ Y W g ∧ ∀ x y, Rd_entry_d x y j → Rd_entry_d y y g := by
  obtain_dep ⟨α, L, Q, G, K, V, d, T, suc, rec, top⟩ := p
  have h := (dj_history0_iff_l k).mp rec
  obtainₛ o, zero := ⟪∅[M]⟫
  have da := suc.predecessor_mem
  have oa := h.diagram.order.ordinal.empty_mem_of_nonempty k ⟨δ, da⟩ zero
  obtain_dep ⟨c, R, so⟩ := h.root_at_l ⟨δ,da⟩ zero
  obtain_dep ⟨j, oj⟩ := h.map_l oa da ((h.diagram.order.ordinal.compare_eq_l Z.1 oa da).imp_right
    (fun t => t.resolve_right (zero δ)))
  obtain_dep ⟨H,S,sys,move⟩ := h.shift_layer_l Z hw zero so top oj ux suc wd reg
  exact ⟨j,H,S,⟨α,L,Q,G,K,V,o,δ,c,R,d,T,rec,zero,so,top,oj⟩,sys,move⟩

end YesMetaZFC.SetTheory.InnerModel
