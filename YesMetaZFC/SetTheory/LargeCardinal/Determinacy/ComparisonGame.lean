import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.BooleanStage
import YesMetaZFC.SetTheory.Descriptive.Game.AnswerContinuity
open scoped YesMetaZFC.Tactic.Slim

/-! # 第一枚 Woodin 下的交替比较博弈

两方不能等待。第一方获胜给出多确定一位的应答，第二方获胜给出连续归约。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

variable {ω B X Y A F E V L R δ : M.Domain} (base : Baire_d I ω B)

theoremₛ Tc_stage_d.det_l (finite : Fseq_space_d I ω ω F) (base : Baire_d I ω B)
    (wd : Woodin_d I δ) (set : Tc_stage_d I ω δ X) : Det_d I ω B F X := by
  obtain ⟨_,_,_,_,_,trees,yes,no,forced⟩ := set
  obtain ⟨_,_,hw,wδ,_,_,rank,_⟩ := id wd
  exact trees.det_l CM base finite yes no (forced.ground_l CM base.1 wd rank
    (ZF.v_ordinal_mem_l I Z rank (hw.eq_l Z.1 base.1 ▸ wδ)) trees)

variable (s : Nat → M.Domain) (onto : Function.Surjective s)
include onto
include base

/-- 在实数域上取蕴含。 -/
theoremₛ Tc_stage_d.imp_l (x : Tc_stage_d I ω δ X) (y : Tc_stage_d I ω δ Y)
    (law : ∀ w, M.mem w A ↔ M.mem w B ∧ (M.mem w X → M.mem w Y)) :
    Tc_stage_d I ω δ A := by
  obtainₛ N,neg := ⟪w ∈ B | w ∉ Y⟫
  obtainₛ D,d := ⟪w ∈ X | w ∈ N⟫
  have no := y.complement_l CM base neg s onto
  apply (x.inter_l CM s onto base.1 no d).complement_l CM base _ s onto
  intro w
  apply (law w).trans
  apply and_congr_right
  intro wb
  rw [d,neg,and_iff_right wb]
  exact ⟨fun h k => k.2 (h k.1),fun h u => Classical.byContradiction fun v => h ⟨u,v⟩⟩

theoremₛ Tc_stage_d.iff_l (x : Tc_stage_d I ω δ X) (y : Tc_stage_d I ω δ Y)
    (law : ∀ w, M.mem w A ↔ M.mem w B ∧ (M.mem w X ↔ M.mem w Y)) :
    Tc_stage_d I ω δ A := by
  obtainₛ S,fs := ⟪w ∈ B | w ∈ X → w ∈ Y⟫
  obtainₛ T,ft := ⟪w ∈ B | w ∈ Y → w ∈ X⟫
  apply (x.imp_l CM base s onto y fs).inter_l CM s onto base.1 (y.imp_l CM base s onto x ft)
  intro w
  rw [law,fs,ft]
  exact ⟨fun h => ⟨⟨h.1,h.2.mp⟩,h.1,h.2.mpr⟩,fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩

/-- 沿实数的位置表抽取坐标。 -/
theoremₛ Tc_stage_d.slice_l (finite : Fseq_space_d I ω ω F)
    {D} (fn : M.IsSetFunctionFromTo I D ω ω) (h : Tc_stage_d I ω δ X) :
    ∃ A, Tc_stage_d I ω δ A ∧
      ∀ w u, M.mem w B → Re_d I D w u → (M.mem w A ↔ M.mem u X) := by
  obtain ⟨f,hf⟩ := rg_exists_l I Z base fn
  obtain ⟨A,ha⟩ := ip_exists_l I Z B f X
  exact ⟨A,h.preimage_l CM s onto base finite (rg_cont_l I Z base finite fn hf)
    (fun _ _ xy => ip_mem_l I hf.1 ha xy),fun w u wb wu => ip_mem_l I hf.1 ha ((hf.2 w u).mpr ⟨wb,wu⟩)⟩

omit base in
theoremₛ tc_compare_l (g : Alt_base_d I ω B F E V L R) (wd : Woodin_d I δ)
    (x : Tc_stage_d I ω δ X) (y : Tc_stage_d I ω δ Y) :
    (∃ f, Fn0_d B B f ∧ Alt_gain_d ω f ∧ ∀ v u, Rd_entry_d v u f → (M.mem u X ↔ M.mem v Y)) ∨
    (∃ f, Cont_d I F B f ∧ ∀ u v, Rd_entry_d u v f → (M.mem u X ↔ ¬ M.mem v Y)) := by
  obtain ⟨D,td,d⟩ := x.slice_l CM g.baire s onto g.space g.clock.first.1
  obtain ⟨K,tk,k⟩ := y.slice_l CM g.baire s onto g.space g.clock.second.1
  obtainₛ W,rule := ⟪w ∈ B | w ∈ D ↔ w ∈ K⟫
  have game := td.iff_l CM g.baire s onto tk rule
  have outcome w u v (wb : M.mem w B) (l : Re_d I L w u) (r : Re_d I R w v) :
      M.mem w W ↔ (M.mem u X ↔ M.mem v Y) := by
    rw [rule,and_iff_right wb,d w u wb l,k w v wb r]
  rcases (gs_det_iff_l Z g.baire g.space g.number (g.parity_l Z)).mp
      (game.det_l CM g.space g.baire wd) with ⟨r,hr,win⟩ | ⟨r,hr,win⟩
  · obtain ⟨f,fn,read,_,gain,_⟩ := g.response_l Z true hr
    refine .inl ⟨f,fn0_of_function_l (ZF.modelsKP Z) fn,gain rfl,fun v u vu => ?_⟩
    obtain ⟨_,_,w,wb,l,r',play⟩ := (read _ _).mp vu
    exact (outcome _ _ _ wb l r').mp (win _ wb play)
  · obtain ⟨f,_,read,_,_,cont⟩ := g.response_l Z false hr
    refine .inr ⟨f,cont,fun u v uv => ?_⟩
    obtain ⟨_,_,w,wb,l,r',play⟩ := (read _ _).mp uv
    have diff := fun same => win _ wb play ((outcome _ _ _ wb l r').mpr same)
    exact ⟨fun hu hv => diff (iff_of_true hu hv),fun hv =>
      Classical.byContradiction fun hu => diff (iff_of_false hu hv)⟩

variable (bit : Bool) in
set_predicate Mm_gain_d / mm_gain_m (ω B X Y f) in M :=
  ⟪Fn0_d(B,B,f) ∧ Alt_gain_d(ω,f) ∧
    ∀ v u, Rd_entry_d(v,u,f) → (u ∈ X ↔ (if bit then v ∉ Y else v ∈ Y))⟫

omit base in
/-- 后一集合通过某个前一集合未通过的检验时，两种比较都由先手获胜。 -/
theoremₛ tc_gain_l (g : Alt_base_d I ω B F E V L R) (wd : Woodin_d I δ) {α}
    (x : Tc_stage_d I ω δ X) (y : Tc_stage_d I ω δ Y)
    (bad : ¬ Tc_stage_d I ω α X) (next : Tc_stage_d I ω α Y) :
    ∃ f h, Mm_gain_d false ω B X Y f ∧ Mm_gain_d true ω B X Y h := by
  obtainₛ N,comp := ⟪v ∈ B | v ∉ Y⟫
  have n := y.complement_l CM g.baire comp s onto
  have n' := next.complement_l CM g.baire comp s onto
  rcases tc_compare_l CM s onto g wd x y with ⟨f,ff,fg,fs⟩ | ⟨f,cont,read⟩
  · rcases tc_compare_l CM s onto g wd x n with ⟨h,hf,hg,hs⟩ | ⟨h,cont,read⟩
    · exact ⟨f,h,⟨ff,fg,fs⟩,hf,hg,fun v u vu => (hs _ _ vu).trans
        ((comp _).trans (and_iff_right (hf.bound_l vu).1))⟩
    · apply False.elim (bad (next.preimage_l CM s onto g.baire g.space cont ?_))
      intro u v uv
      rw [read u v uv,comp,and_iff_right (cont.1.output_mem_of_pairMember uv)]
      exact Classical.not_not
  · apply False.elim (bad (n'.preimage_l CM s onto g.baire g.space cont ?_))
    intro u v uv
    rw [read u v uv,comp,and_iff_right (cont.1.output_mem_of_pairMember uv)]

end YesMetaZFC.SetTheory.LargeCardinal
