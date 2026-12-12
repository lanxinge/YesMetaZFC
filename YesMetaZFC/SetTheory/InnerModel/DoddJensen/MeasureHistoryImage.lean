import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryRecursion
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureDiagramImage
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureLimitImage
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureStageImage

/-! # 单测度历史与不良基停点的传递绝对性

阶段列与前缀都是原模型中的实际表。每条后继或极限证书沿同一嵌入上传，
保留原历史的全部阶段、常值箭头及规范极限。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (k : M.Models KP) (l : N.Models KP)
  (e : M.Domain → N.Domain) (ei : Function.Injective e)
  (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
include k l ei full

private theorem dj_restr_image_l {G D g : M.Domain} (h : Dj_restr_d G D g) : Dj_restr_d (e G) (e D) (e g) := by
  have read {a b F : M.Domain} : Rd_entry_d a b F ↔ Rd_entry_d (e a) (e b) (e F) :=
    image_entry_iff_l e ei full (KP.exists_pair k) l.1 a b F
  have mem {a b : M.Domain} := image_member_l e ei full (a := a) (b := b)
  refine ⟨?_, fun x y => ⟨?_, ?_⟩⟩
  · intro p hp
    obtain_dep ⟨q, hq, rfl⟩ := (full g p).mp hp
    obtain_dep ⟨a, b, t⟩ := h.1 q hq
    exact ⟨e a, e b, image_kpair_l e full t⟩
  · intro xy
    obtain_dep ⟨a, b, ab, rfl, rfl⟩ := (image_entries_l e full h.1 _ _).mp xy
    obtain_dep ⟨ha, ab⟩ := (h.2 a b).mp ab
    exact ⟨mem.mpr ha, read.mp ab⟩
  · rintro ⟨hx, xy⟩
    obtain_dep ⟨a, b, ab, rfl, rfl⟩ := image_entry_pull_l k l.1 e ei full xy
    exact read.mp ((h.2 a b).mpr ⟨mem.mp hx, ab⟩)

private theorem dj_prefix_image_l {β L Q G K U t q g a u : M.Domain}
    (p : Dj_prefix_d β L Q G K U t q g a u) :
    Dj_prefix_d (e β) (e L) (e Q) (e G) (e K) (e U) (e t) (e q) (e g) (e a) (e u) := by
  have read {a b F : M.Domain} : Rd_entry_d a b F ↔ Rd_entry_d (e a) (e b) (e F) :=
    image_entry_iff_l e ei full (KP.exists_pair k) l.1 a b F
  have mem {a b : M.Domain} := image_member_l e ei full (a := a) (b := b)
  refine ⟨?_, ?_, dj_restr_image_l k l e ei full p.2.2.1, dj_restr_image_l k l e ei full p.2.2.2.1,
    dj_restr_image_l k l e ei full p.2.2.2.2.1, dj_restr_image_l k l e ei full p.2.2.2.2.2⟩
  · intro r hr
    obtain_dep ⟨w, hw, rfl⟩ := (full t r).mp hr
    obtain_dep ⟨i, j, tag⟩ := p.1 w hw
    exact ⟨e i, e j, image_kpair_l e full tag⟩
  · intro i j
    constructor
    · intro ij
      obtain_dep ⟨x, y, xy, rfl, rfl⟩ := (image_entries_l e full p.1 _ _).mp ij
      obtain_dep ⟨hx, hy, xy⟩ := (p.2.1 x y).mp xy
      exact ⟨mem.mpr hx, mem.mpr hy, read.mp xy⟩
    · rintro ⟨hi, hj, ij⟩
      obtain_dep ⟨x, y, xy, rfl, rfl⟩ := image_entry_pull_l k l.1 e ei full ij
      exact read.mp ((p.2.1 x y).mpr ⟨mem.mp hi, mem.mp hj, xy⟩)

theorem dj_at_pull_l {Q K V : M.Domain} {i a X U c R : N.Domain}
    (at' : Dj_at_d (e Q) (e K) (e V) i a X U c R) : ∃ i₀ a₀ X₀ U₀ c₀ R₀,
    Dj_at_d Q K V i₀ a₀ X₀ U₀ c₀ R₀ ∧ e i₀ = i ∧ e a₀ = a ∧ e X₀ = X ∧ e U₀ = U ∧ e c₀ = c ∧ e R₀ = R := by
  obtain_dep ⟨ia, iU, ic, model⟩ := at'
  obtain_dep ⟨i₀, a₀, ia₀, rfl, rfl⟩ := image_entry_pull_l k l.1 e ei full ia
  obtain_dep ⟨_, U₀, _, _, rfl⟩ := image_entry_pull_l k l.1 e ei full iU
  obtain_dep ⟨_, c₀, _, _, rfl⟩ := image_entry_pull_l k l.1 e ei full ic
  obtain_dep ⟨X₀, R₀, _, rfl, rfl⟩ := image_kpair_pull_l k l.1 e ei full ((smdl0_iff_l l).mp model).1
  let ρ : Env M 3 := ⟨fun j => [c₀, X₀, R₀].get j, fun _ => c₀⟩
  have m := (smdl0_sat_l k.1 ρ (.bound 0) (.bound 1) (.bound 2)).mp
    ((delta0_image_l e ei full (smdl0_delta_l (.bound 0) (.bound 1) (.bound 2)) ρ).mpr
      ((smdl0_sat_l l.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2)).mpr model))
  have read a b F : Rd_entry_d a b F ↔ Rd_entry_d (e a) (e b) (e F) :=
    image_entry_iff_l e ei full (KP.exists_pair k) l.1 a b F
  exact ⟨i₀, a₀, X₀, U₀, c₀, R₀, ⟨ia₀, (read i₀ U₀ V).mpr iU, (read i₀ c₀ Q).mpr ic, m⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem dj_stage_model_image_l {X U c A R : M.Domain}
    (h : Dj_stage_model_d (kp_pair_l k) X U c A R) : Dj_stage_model_d (kp_pair_l l) (e X) (e U) (e c) (e A) (e R) := by
  let ρ : Env M 3 := ⟨fun j => [U, X, A].get j, fun _ => X⟩
  have cut : Ra_cut_d (e U) (e X) (e A) :=
    (ra_cut_sat_l (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2)).mp
      ((delta0_image_l e ei full (ra_cut_delta_l (.bound 0) (.bound 1) (.bound 2)) ρ).mp
        ((ra_cut_sat_l ρ (.bound 0) (.bound 1) (.bound 2)).mpr h.1))
  exact ⟨cut, image_spred_l e ei full k l h.2⟩

theorem Dj_history_d.image_l {D X U α L Q G K V : M.Domain} (h : Dj_history_d k D X U α L Q G K V) :
    Dj_history_d l (e D) (e X) (e U) (e α) (e L) (e Q) (e G) (e K) (e V) := by
  have read {a b F : M.Domain} : Rd_entry_d a b F ↔ Rd_entry_d (e a) (e b) (e F) :=
    image_entry_iff_l e ei full (KP.exists_pair k) l.1 a b F
  have map {i j f : M.Domain} := it_map_image_l k l e ei full (G := G) (i := i) (j := j) (f := f)
  have mem {a b : M.Domain} := image_member_l e ei full (a := a) (b := b)
  have pull {i a Y W c R : N.Domain} (s : Dj_at_d (e Q) (e K) (e V) i a Y W c R) := dj_at_pull_l k l e ei full s
  have linear i j hi hj := h.linear i hi j hj
  refine ⟨it_rel_diagram_image_l k l e ei full h.diagram linear,
    (fun i hi j hj => (dj_linear_order_image_l k l e ei full h.diagram.order linear).2 i j hi hj),
    KP.kp_function_image_l k l e ei full h.index_function, kp_domain_image_l k l e ei full h.index_domain,
    KP.kp_function_image_l k l e ei full h.measure_function, kp_domain_image_l k l e ei full h.measure_domain,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i a Y W c R s
    obtain_dep ⟨i₀, a₀, Y₀, W₀, c₀, R₀, t, rfl, rfl, rfl, rfl, rfl, rfl⟩ := pull s
    obtain_dep ⟨stage, P, pr⟩ := h.stages i₀ a₀ Y₀ W₀ c₀ R₀ t
    obtain_dep ⟨β, ob, val⟩ := stage.level
    exact ⟨(dj_stage_image_iff_l k l e ei full ob val).mp stage, e P, dj_stage_model_image_l k l e ei full pr⟩
  · intro i j f a b ij ia jb
    obtain_dep ⟨i₀, j₀, f₀, t, rfl, rfl, rfl⟩ := it_map_pull_l k l e ei full ij
    obtain_dep ⟨_, a₀, _, _, rfl⟩ := image_entry_pull_l k l.1 e ei full ia
    obtain_dep ⟨_, b₀, _, _, rfl⟩ := image_entry_pull_l k l.1 e ei full jb
    exact read.mp (h.critical i₀ j₀ f₀ a₀ b₀ t (read.mpr ia) (read.mpr jb))
  · intro i a Y W c R zero s
    obtain_dep ⟨i₀, a₀, Y₀, W₀, c₀, R₀, t, rfl, rfl, rfl, rfl, rfl, rfl⟩ := pull s
    obtain ⟨hd, hx, hu⟩ := h.root i₀ a₀ Y₀ W₀ c₀ R₀ (fun x hx => zero (e x) (mem.mpr hx)) t
    exact ⟨congrArg e hd, congrArg e hx, congrArg e hu⟩
  · intro i j a Y W c R b Y' W' d S ij s t
    obtain_dep ⟨i₀, a₀, Y₀, W₀, c₀, R₀, s₀, rfl, rfl, rfl, rfl, rfl, rfl⟩ := pull s
    obtain_dep ⟨j₀, b₀, Y₁, W₁, d₀, S₀, t₀, rfl, rfl, rfl, rfl, rfl, rfl⟩ := pull t
    obtain_dep ⟨f, hG, step⟩ := h.successor i₀ j₀ a₀ Y₀ W₀ c₀ R₀ b₀ Y₁ W₁ d₀ S₀
      ((image_successor_iff_l k l.1 e ei full).mpr ij) s₀ t₀
    exact ⟨e f, map.mp hG, step.image_l k l e ei full⟩
  · intro j b Y W d S lim st
    obtain_dep ⟨j₀, b₀, Y₀, W₀, d₀, S₀, t, rfl, rfl, rfl, rfl, rfl, rfl⟩ := pull st
    obtain_dep ⟨L₀, Q₀, G₀, A₀, U₀, P₀, pre, step, leg⟩ := h.limit j₀ b₀ Y₀ W₀ d₀ S₀
      ((KP.kp_limit_image_l k l e ei full).mpr lim) t
    refine ⟨e L₀, e Q₀, e G₀, e A₀, e U₀, e P₀, dj_prefix_image_l k l e ei full pre,
      step.image_l k l e ei full, fun i f => ⟨?_, ?_⟩⟩
    · intro fi
      obtain_dep ⟨i₀, f₀, fi₀, rfl, rfl⟩ := image_entry_pull_l k l.1 e ei full fi
      obtain_dep ⟨hi, ij⟩ := (leg i₀ f₀).mp fi₀
      exact ⟨mem.mpr hi, map.mp ij⟩
    · rintro ⟨hi, ij⟩
      obtain_dep ⟨i₀, _, rfl⟩ := (full j₀ i).mp hi
      obtain_dep ⟨_, _, f₀, _, _, _, rfl⟩ := it_map_pull_l k l e ei full ij
      exact read.mp ((leg i₀ f₀).mpr ⟨mem.mp hi, map.mpr ij⟩)

theorem Dj_history_stop_d.image_l {α L Q G K V : M.Domain} (h : Dj_history_stop_d α L Q G K V) :
    Dj_history_stop_d (e α) (e L) (e Q) (e G) (e K) (e V) := by
  rcases h with ⟨i, a, X, U, c, R, suc, at', bad⟩ | ⟨lim, bad⟩
  · have read {a b F : M.Domain} : Rd_entry_d a b F ↔ Rd_entry_d (e a) (e b) (e F) :=
      image_entry_iff_l e ei full (KP.exists_pair k) l.1 a b F
    exact .inl ⟨e i, e a, e X, e U, e c, e R, (image_successor_iff_l k l.1 e ei full).mp suc,
      ⟨read.mp at'.1, read.mp at'.2.1, read.mp at'.2.2.1,
        (smdl0_iff_l l).mpr (image_smdl_l e ei full k l ((smdl0_iff_l k).mp at'.2.2.2))⟩,
      bad.image_l k l e ei full⟩
  · exact .inr ⟨(KP.kp_limit_image_l k l e ei full).mp lim, bad.image_l k l e ei full⟩

omit k l in
theorem Dj_iterable_d.reflect_l (Z : M.Models ZF) (W : N.Models ZF) {D X U : M.Domain}
    (stage : Dj_stage_d D X U) (h : Dj_iterable_d (ZF.modelsKP W) (e D) (e X) (e U)) :
    Dj_iterable_d (ZF.modelsKP Z) D X U := by
  let k := ZF.modelsKP Z
  let l := ZF.modelsKP W
  apply (dj_iterable_iff_l Z stage).mpr
  rintro ⟨α, L, Q, G, K, V, history, stop⟩
  have outer := history.image_l k l e ei full
  obtain_dep ⟨β, ob, s⟩ := KP.ordinal_successor_l l outer.diagram.order.ordinal
  obtain_dep ⟨l₀, q, g, a, u, hp⟩ := h β ob
  balance [outer.stop_l, ((dj_history0_iff_l l).mp hp), stop.image_l, s.predecessor_mem]

end YesMetaZFC.SetTheory.InnerModel
