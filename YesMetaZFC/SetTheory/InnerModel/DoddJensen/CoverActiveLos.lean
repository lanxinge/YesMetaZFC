import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActivePredicate

/-! # 带活动谓词的逐点 Σ₁ 真值

代表的值可以无界。先把有限多个代表的逐点值合成一枚实参，再使用
零级解释器。向 j 提交的仍只是成功表，返回值由另一个同级代表承载。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Dj_active_m
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω η B d U W Y P N j V c S : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (h : Dj_active_m k ω η B d U W Y P)
  (t : Dj_collapse_m k h.V η B h.a W N j h.Ξ)
local_alias "Src" => smdl_structure_l I (R := h.R) h.model.1.2.1

theoremₛ select_l (s : Dj_site_m t) {n} (f : Fin n → M.Domain) (fw : ∀ i, M.mem (f i) s.W)
    {φ : Formula 1 (n+1)} (pr : Pr_sigma1_d φ) (cl : φ.FreeClosed) :
    ∃ A g, M.mem A B ∧ M.mem g s.W ∧ M.MemberSubset A s.v ∧
      ∀ i, M.mem i s.v → ∀ ρ : Env Src n, (∀ j, Rd_entry_d i (ρ.bound j).val (f j)) →
        (M.mem i A ↔ ∃ y, Formula.satisfies (ρ.push y) φ) ∧
        (M.mem i A → ∀ y : Src.Domain, Rd_entry_d i y.val g → Formula.satisfies (ρ.push y) φ) := by
  let b := h.toRa_measured_m
  have mw := h.prev_l Z
  obtain_dep ⟨u,cu,vals⟩ := h.inputs_l Z s.win.pool f fw
  obtain_dep ⟨v,cv,a,aw,rows⟩ := b.pack_l Z mw u cu
  obtain_dep ⟨p,q,pw,qw,ask⟩ := h.base.select_l Z h.omega h.old h.layer
    (ja_value_closed_l K h.old h.layer) (ra_order_coherence_l K h.rank h.order).2.1 h.model a aw pr cl
  obtain_dep ⟨A,ab,read⟩ := h.trace_of_l Z s.low (cv.query_l Z b (b.eval_l Z mw) pw)
  obtain_dep ⟨w,cw,run⟩ := b.run_l Z cv qw
  obtain_dep ⟨g,gw,ret⟩ := h.realize_l Z s.low s.win.pool cw
  refine ⟨A,g,ab,gw,fun i ia => ((read i).mp ia).1,?_⟩
  intro i iv ρ args
  have iw := s.inside_l Z iv
  have same l := (fn0_function_l k (s.win.functions _ (fw l))).1.2 i _ _ (vals i iv l) (args l)
  obtain ⟨pos,pick⟩ := ask _ (cv.into_l Z b iw) ρ fun l => same l ▸ rows i iw l
  have iff' := ((read i).trans (and_iff_right iv)).trans pos
  refine ⟨iff',fun ia y iy => ?_⟩
  obtain_dep ⟨z,mz,good⟩ := pick (iff'.mp ia)
  have base := b.base_l Z
  have zw := mz.unique_l Z base.trans base.closed h.base.functions_l.1 (run i iw)
  have eq : z = y := Subtype.ext (zw.trans
    ((fn0_function_l k (s.win.functions _ gw)).1.2 i _ _ (ret i iv) iy))
  exact eq ▸ good

theoremₛ predicate_l (s : Dj_site_m t) {f} (fw : M.mem f s.W) :
    ∃ A, M.mem A B ∧ ∀ i, M.mem i A ↔ M.mem i s.v ∧
      ∀ x, Rd_entry_d i x f → M.mem x h.V := by
  let φ : Formula 1 2 := .mem (.bound 1) (.bound 1)
  obtain_dep ⟨A,_,ab,_,sub,test⟩ := h.select_l Z t s (fun _ : Fin 1 => f) (fun _ => fw)
    (φ := φ) (.bounded (.predicate _)) ⟨rfl,rfl⟩
  refine ⟨A,ab,fun i => ⟨fun ia => ⟨sub _ ia,?_⟩,?_⟩⟩
  · intro x ix
    let z : Src.Domain := ⟨x,((s.win.functions _ fw).bound_l ix).2⟩
    let ρ : Env Src 1 := ⟨fun _ => z,fun _ => z⟩
    obtain_dep ⟨_,ok⟩ := (test i (sub _ ia) ρ (fun _ => ix)).1.mp ia
    exact (spred_read_l I k h.model x x).1.mp ok
  · rintro ⟨iv,all⟩
    obtain_dep ⟨x,xw,ix⟩ := (s.win.functions _ fw).2.1 i iv
    let z : Src.Domain := ⟨x,xw⟩
    let ρ : Env Src 1 := ⟨fun _ => z,fun _ => z⟩
    exact (test i iv ρ (fun _ => ix)).1.mpr ⟨z,(spred_read_l I k h.model x x).1.mpr (all x ix)⟩

theoremₛ los_l (image : Dj_pred_image_d η W h.Ξ j t.F t.B h.V V) (dst : Spred_d I c t.U V S) :
    Dj_pred_los_d t h.model dst := by
  refine ⟨?_,fun s {_} f fw _ => h.select_l Z t s f fw⟩
  intro s f y fw out
  obtain_dep ⟨A,ab,read⟩ := h.predicate_l Z t s fw
  exact image.truth_l Z t s fw out ab read

end YesMetaZFC.SetTheory.InnerModel.Dj_active_m
