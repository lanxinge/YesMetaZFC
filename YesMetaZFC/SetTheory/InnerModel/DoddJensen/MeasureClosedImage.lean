import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureClosedSuccessor
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryCopyBound
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureShift

/-! # 短函数封闭性沿迭代图的运输
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {D Y B X U α L₀ Q₀ G₀ K₀ V₀ L Q G K V J init z : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "kp" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_history_d.low_closed_l {i j a T W c R b H P d S f A E}
    (h : Dj_history_d k D X U α L Q G K V)
    (si : Dj_at_d Q K V i a T W c R) (sj : Dj_at_d Q K V j b H P d S)
    (ij : It_map_d G i j f) (ae : Rd_entry_d A E f)
    (closed : Dj_low_closed_d a A T) : Dj_low_closed_d b E H := by
  obtain_dep ⟨st, C, src⟩ := h.stages i a T W c R si
  obtain_dep ⟨en, F, dst⟩ := h.stages j b H P d S sj
  obtain_dep ⟨_, _, lt⟩ := st.level
  obtain_dep ⟨_, _, lh⟩ := en.level
  have g := (h.elementary_l Z).arrows i j f c T C R d H F S ij si.2.2.1 sj.2.2.1 src.2 dst.2
  exact (g.low_closed_l k src.2 dst.2 (ja_value_trans_l kp lt) (ja_value_trans_l kp lh) ae
    (h.critical i j f a b ij si.1 sj.1)).mp closed

namespace Dj_copy_record_d
variable (s : Dj_history_d k D Y B α L₀ Q₀ G₀ K₀ V₀)
  (h : Dj_history_d k D X U α L Q G K V)
  (rec : Dj_copy_record_d k α Q₀ G₀ K₀ V₀ Q G K V init J)
  (hz : M.mem z α) (zero : ∀ x, ¬ M.mem x z) (yx : M.mem Y X) (tr : M.TransitiveSet Y)
  (inc : ∀ x y, Rd_entry_d x y init ↔ M.mem x Y ∧ x = y)
include s h rec hz zero yx tr inc

/-- 复制满射到根初段的像时，两个载体已经传递，于是复制逐点恒等。 -/
theoremₛ identify_l {i a T N c R b H W d S f A q}
    (si : Dj_at_d Q₀ K₀ V₀ i a T N c R) (ti : Dj_at_d Q K V i b H W d S)
    (zi : It_map_d G z i f) (ya : Rd_entry_d Y A f) (iq : Rd_entry_d i q J)
    (onto : ∀ y, M.mem y A → ∃ x, Rd_entry_d x y q) :
    T = A ∧ a = b ∧ ∀ x, M.mem x T → Rd_entry_d x x q := by
  obtain_dep ⟨d₀, X₀, U₀, d', S', root⟩ := h.at_l hz
  obtain ⟨rfl, rfl, rfl⟩ := h.root z d₀ X₀ U₀ d' S' zero root
  have ta := h.trans_image_l Z root ti zi ya tr
  obtain_dep ⟨st, C, src⟩ := s.stages i a T N c R si
  obtain_dep ⟨_, P, dst⟩ := h.stages i b H W d S ti
  obtain_dep ⟨_, _, lt⟩ := st.level
  have rec' := (dj_copy_check_iff_l Z s h).mp rec.1
  have m := rec'.stages i q c T C R d H P S iq si.2.2.1 ti.2.2.1 src.2 dst.2
  have bound := rec.range_bounded_l Z s h hz zero yx tr
    (fun x y xy => ((inc x y).mp xy).2 ▸ ((inc x y).mp xy).1) i f A q zi ya iq
  have col : Mc_map_d T A q :=
    ⟨(fn0_of_function_l k m.inject.1).retarget_l bound, onto, fun _ _ _ _ =>
      m.mem_l k src.2 dst.2⟩
  have eq {x y} (xy : Rd_entry_d x y q) :=
    mc_fixed_transitive_l kp (ja_value_trans_l kp lt) (fun _ hx => hx)
      (col.function.bound_l xy).1 (col.canonical_l kp ta xy)
  have fixed x (xt : M.mem x T) : Rd_entry_d x x q := by
    obtain_dep ⟨y, _, xy⟩ := col.function.2.1 x xt
    exact (eq xy).symm ▸ xy
  refine ⟨Z.1.eq_of_same_members T A (fun x => ⟨fun xt => (col.function.bound_l (fixed x xt)).2, ?_⟩),
    eq (rec'.critical i q a b iq si.1 ti.1), fixed⟩
  intro xa
  obtain_dep ⟨y, yx'⟩ := onto x xa
  exact eq yx' ▸ (col.function.bound_l yx').1

end Dj_copy_record_d

end YesMetaZFC.SetTheory.InnerModel
