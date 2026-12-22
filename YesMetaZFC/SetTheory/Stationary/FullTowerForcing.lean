import YesMetaZFC.SetTheory.Stationary.FullTowerTruth

/-! # 原始塔代表上的真值逻辑

共同泛型条件先实际承载有限参数。否定由地面二择稠密集处理；存在量词由
地模型中的真实见证函数处理。所有保持律从交迹复合与函数单值性推出。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "hKP" => ZF.modelsKP hZF
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

noncomputable defₛ Ft_cover_d {n} {G} (a : M.Domain) (r : Fin n → Ft_rep_m I G) : Prop :=
  ∀ i, Ft_le_d (M := M) a (r i).condition

noncomputable defₛ Ft_holds_d .. (φ : Formula 0 n)
    (r) (o : M.Domain) : Prop :=
  ∃ a, G a ∧ Ft_cover_d hZF a r ∧ ∀ z, M.mem z a → Ft_point_d hKP φ r o z

theoremₛ ft_point_decode_l .. (φ r) (o z : M.Domain) (w : Fin n → M.Domain)
    (hw : ∀ i, Ft_eval_d I (r i) z (w i)) : Ft_point_d hKP φ r o z ↔
      Definitional.Semantics.satisfies Semantics.interpretation (⟨w, fun _ => o⟩ : Env M n) φ := by
  constructor
  · rintro ⟨v, hv, ht⟩
    have eq : v = w := funext fun i => (r i).eval_unique_l I hZF.1 (hv i) (hw i)
    exact eq ▸ ht
  · balance via []

theoremₛ ft_values_total_l .. {G} {a z}
    (r) (cover : Ft_cover_d hZF a r) (hz : M.mem z a) :
    ∃ w : Fin n → M.Domain, ∀ i, Ft_eval_d I (r i) z (w i) :=
  wt_collect_l (fun i => (r i).eval_total_l I hZF.1 (cover i) hz)

theoremₛ ft_point_neg_l ..
    (φ r o cover hz) :
    Ft_point_d hKP (.neg φ) r o z ↔ ¬ Ft_point_d hKP φ r o z := by
  obtainₛ w from ft_values_total_l hZF r cover hz
  exact (ft_point_decode_l hZF (.neg φ) r o z w hw).trans
    (not_congr (ft_point_decode_l hZF φ r o z w hw)).symm

theoremₛ ft_point_refine_l .. {G} {a b}
    (φ r o cover) (below : Ft_le_d (M := M) b a)
    (truth : ∀ z, M.mem z a → Ft_point_d hKP φ r o z) :
    ∀ z, M.mem z b → Ft_point_d hKP φ r o z := by
  obtain_dep ⟨X, Y, _, hY, _, trace⟩ := below
  intro z hz
  obtain_dep ⟨t, ht, cap⟩ := trace z hz
  obtain_dep ⟨w, hw, hp⟩ := truth t ht
  exact ⟨w, fun i => ((r i).eval_trace_l I (ft_le_read_l hZF.1 hY (r i).union (cover i)).1 cap).mpr (hw i), hp⟩

variable {ω δ V P R : M.Domain} {G : M.Domain → Prop}
  (hω : M.IsOmega ω) (hV : V_d (kp_pair_l (ZF.modelsKP hZF)) δ V)
  (carrier : Ft_refines_d (kp_pair_l (ZF.modelsKP hZF)) ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)

include order generic in
theoremₛ ft_common_reps_l .. (r) : ∃ a, G a ∧ Ft_cover_d hZF a r := by
  induction n with
  | zero =>
    obtainₛ a from generic.inhabited
    exact ⟨a, ha, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain_dep ⟨a, ha, cover⟩ := ih (fun i => r i.succ)
    obtain_dep ⟨b, hb, br, ba⟩ := ft_generic_common_l order generic (r 0).generic ha
    exact ⟨b, hb, Fin.cases br (fun i => ft_le_trans_l hZF.1 ba (cover i))⟩

include carrier order generic

omit order in
theoremₛ ft_holds_false_l .. (r o) :
    ¬ Ft_holds_d hZF (.falsum : Formula 0 n) r o := by
  rintro ⟨a, ha, _, truth⟩
  obtain_dep ⟨_,_,_,_,hs⟩ := carrier.valid a (generic.proper a ha).1
  obtainₛ z from hs.2.2.1
  obtain_dep ⟨_, _, h⟩ := truth z hz
  exact h

omit carrier in
theoremₛ ft_holds_true_l .. (r o) :
    Ft_holds_d hZF (.truth : Formula 0 n) r o := by
  obtain_dep ⟨a, ha, cover⟩ := fillₛ ft_common_reps_l via [r]
  exact ⟨a, ha, cover, fun z hz => (ft_values_total_l hZF r cover hz).imp fun w hw => ⟨hw, True.intro⟩⟩

omit carrier in
theoremₛ ft_holds_and_l .. (φ ψ : Formula 0 n) (r o) :
    Ft_holds_d hZF (.conj φ ψ) r o ↔ Ft_holds_d hZF φ r o ∧ Ft_holds_d hZF ψ r o := by
  constructor
  · rintro ⟨a, ha, cover, truth⟩
    exact ⟨⟨a, ha, cover, fun z hz => (truth z hz).elim fun w hw => ⟨w, hw.1, hw.2.1⟩⟩,
      ⟨a, ha, cover, fun z hz => (truth z hz).elim fun w hw => ⟨w, hw.1, hw.2.2⟩⟩⟩
  · rintro ⟨⟨a, ha, ca, ta⟩, ⟨b, hb, cb, tb⟩⟩
    obtain_dep ⟨c, hc, hca, hcb⟩ := ft_generic_common_l order generic ha hb
    refine ⟨c, hc, fun i => ft_le_trans_l hZF.1 hca (ca i), fun z hz => ?_⟩
    obtain_dep ⟨w, hw, hφ⟩ := fillₛ ft_point_refine_l via [ca]
    have hψ := (ft_point_decode_l hZF ψ r o z w hw).mp (fillₛ ft_point_refine_l via [cb])
    exact ⟨w, hw, hφ, hψ⟩

include hω hV in
theoremₛ ft_holds_neg_l .. (φ) (hφ : φ.FreeClosed)
    (r o) :
    Ft_holds_d hZF (.neg φ) r o ↔ ¬ Ft_holds_d hZF φ r o := by
  constructor
  · rintro ⟨a, ha, ca, ta⟩ ⟨b, hb, cb, tb⟩
    obtain_dep ⟨c, hc, hca, hcb⟩ := ft_generic_common_l order generic ha hb
    obtain_dep ⟨_,_,_,_,hs⟩ := carrier.valid c (generic.proper c hc).1
    obtainₛ z from hs.2.2.1
    exact (ft_point_neg_l hZF φ r o (fun i => ft_le_trans_l hZF.1 hca (ca i)) hz).mp
      (fillₛ ft_point_refine_l via [ca]) (fillₛ ft_point_refine_l via [cb])
  · intro no
    obtain_dep ⟨a, ha, ca⟩ := fillₛ ft_common_reps_l via [r]
    obtain_dep ⟨b, hb, below, decided⟩ := fillₛ ft_generic_decides_l via
      [ft_point_schema_m φ hφ, ft_parameter_env_l hKP r o]
    have cb : Ft_cover_d hZF b r := fun i => ft_le_trans_l hZF.1 below (ca i)
    rcases decided with positive | negative
    · exact (no ⟨b, hb, cb, fun z hz => (ft_point_schema_sat_l hKP φ hφ r o z).mp (positive z hz)⟩).elim
    · exact ⟨b, hb, cb, fun z hz => (ft_point_neg_l hZF φ r o cb hz).mpr
        (fun h => negative z hz ((ft_point_schema_sat_l hKP φ hφ r o z).mpr h))⟩

omit carrier order generic in
/-- 存在量词的见证是地模型里的实际函数图，随后成为同条件的原始代表。 -/
theoremₛ ft_holds_exists_l (hZFC : M.Models ZFC) .. (φ : Formula 0 (n+1)) (hφ : φ.FreeClosed)
    (r o) :
    Ft_holds_d hZF (.existsE φ) r o ↔ ∃ s : Ft_rep_m I G, Ft_holds_d hZF φ (Fin.cases s r) o := by
  constructor
  · rintro ⟨a, ha, cover, truth⟩
    obtain_dep ⟨B, f, hf, values⟩ := fillₛ ft_witness_function_l via []
    letₛ X := ⟪⋃a⟫
    let s : Ft_rep_m I G := ⟨a, X, hX, f, hf.1, hf.2.1, ha⟩
    refine ⟨s, a, ha, Fin.cases (ft_le_refl_l hX) cover, fun z hz => ?_⟩
    chaseₛ [hf] at z as ⟨x, _, hzx⟩
    obtain_dep ⟨w, hw, ht⟩ := values z x hzx
    exact ⟨Fin.cases x w, Fin.cases ((s.eval_at_l I hZF.1 hz).mpr hzx) hw, ht⟩
  · rintro ⟨s, a, ha, cover, truth⟩
    refine ⟨a, ha, fun i => cover i.succ, fun z hz => ?_⟩
    obtain_dep ⟨w, hw, ht⟩ := truth z hz
    refine ⟨fun i => w i.succ, fun i => hw i.succ, w 0, ?_⟩
    have eq : (⟨fun i => w i.succ, fun _ => o⟩ : Env M n).push (w 0) = (⟨w, fun _ => o⟩ : Env M (n+1)) := by
      apply congrArg (fun b => (⟨b, fun _ => o⟩ : Env M (n+1)))
      rowₛ
    exact eq.symm ▸ ht

omit carrier order generic in
theoremₛ ft_holds_equiv_l .. (φ ψ r o)
    (same : ∀ w : Fin n → M.Domain,
      Definitional.Semantics.satisfies Semantics.interpretation (⟨w, fun _ => o⟩ : Env M n) φ ↔
      Definitional.Semantics.satisfies Semantics.interpretation (⟨w, fun _ => o⟩ : Env M n) ψ) :
    Ft_holds_d hZF φ r o ↔ Ft_holds_d hZF ψ r o := by
  have change {φ ψ : Formula 0 n} (same : ∀ w : Fin n → M.Domain,
      Definitional.Semantics.satisfies Semantics.interpretation (⟨w, fun _ => o⟩ : Env M n) φ →
      Definitional.Semantics.satisfies Semantics.interpretation (⟨w, fun _ => o⟩ : Env M n) ψ)
      (h : Ft_holds_d hZF φ r o) : Ft_holds_d hZF ψ r o := by
    obtain_dep ⟨a, ha, cover, truth⟩ := h
    exact ⟨a, ha, cover, fun z hz => (truth z hz).elim fun w hw => ⟨w, hw.1, same w hw.2⟩⟩
  exact ⟨change (fun w => (same w).mp), change (fun w => (same w).mpr)⟩

include hω hV

theoremₛ ft_holds_or_l .. (φ ψ hφ) (hψ : ψ.FreeClosed)
    (r o) :
    Ft_holds_d hZF (.disj φ ψ) r o ↔ Ft_holds_d hZF φ r o ∨ Ft_holds_d hZF ψ r o := by
  have dm (P Q : Prop) : (P ∨ Q) ↔ ¬ (¬ P ∧ ¬ Q) :=
    ⟨fun h hn => h.elim hn.1 hn.2, fun h => Classical.byContradiction
      (fun no => h ⟨fun hp => no (Or.inl hp), fun hq => no (Or.inr hq)⟩)⟩
  rw [ft_holds_equiv_l hZF (.disj φ ψ) (.neg (.conj (.neg φ) (.neg ψ))) r o (fun _ => dm _ _),
    ft_holds_neg_l hZF hω hV carrier order generic (.conj (.neg φ) (.neg ψ)) ⟨hφ, hψ⟩,
    ft_holds_and_l hZF order generic,
    ft_holds_neg_l hZF hω hV carrier order generic φ hφ,
    ft_holds_neg_l hZF hω hV carrier order generic ψ hψ]
  exact (dm _ _).symm

theoremₛ ft_holds_imp_l .. (φ ψ hφ hψ r o) :
    Ft_holds_d hZF (.imp φ ψ) r o ↔ (Ft_holds_d hZF φ r o → Ft_holds_d hZF ψ r o) := by
  have dm (P Q : Prop) : (P → Q) ↔ ¬ (P ∧ ¬ Q) :=
    ⟨fun h hn => hn.2 (h hn.1), fun h hp => Classical.byContradiction (fun hn => h ⟨hp, hn⟩)⟩
  rw [ft_holds_equiv_l hZF (.imp φ ψ) (.neg (.conj φ (.neg ψ))) r o (fun _ => dm _ _),
    ft_holds_neg_l hZF hω hV carrier order generic (.conj φ (.neg ψ)) ⟨hφ, hψ⟩,
    ft_holds_and_l hZF order generic,
    ft_holds_neg_l hZF hω hV carrier order generic ψ hψ]
  exact (dm _ _).symm

theoremₛ ft_holds_iff_l .. (φ ψ hφ hψ r o) :
    Ft_holds_d hZF (.iff φ ψ) r o ↔ (Ft_holds_d hZF φ r o ↔ Ft_holds_d hZF ψ r o) := by
  rw [ft_holds_equiv_l hZF (.iff φ ψ) (.conj (.imp φ ψ) (.imp ψ φ)) r o
    (fun _ => ⟨fun h => ⟨h.mp, h.mpr⟩, fun h => ⟨h.1, h.2⟩⟩), ft_holds_and_l hZF order generic,
    ft_holds_imp_l hZF hω hV carrier order generic φ ψ hφ hψ,
    ft_holds_imp_l hZF hω hV carrier order generic ψ φ hψ hφ]
  balance via []

theoremₛ ft_holds_all_l (hZFC) .. (φ hφ r o) :
    Ft_holds_d hZF (.forallE φ) r o ↔ ∀ s : Ft_rep_m I G, Ft_holds_d hZF φ (Fin.cases s r) o := by
  have same (w : Fin n → M.Domain) :
      Definitional.Semantics.satisfies Semantics.interpretation (⟨w, fun _ => o⟩ : Env M n) (.forallE φ) ↔
      Definitional.Semantics.satisfies Semantics.interpretation (⟨w, fun _ => o⟩ : Env M n) (.neg (.existsE (.neg φ))) := by
    change (∀ x, _) ↔ ¬ ∃ x, ¬ _
    exact ⟨fun h ⟨x, hx⟩ => hx (h x), fun h x => Classical.byContradiction (fun hx => h ⟨x, hx⟩)⟩
  rw [ft_holds_equiv_l hZF _ _ r o same,
    ft_holds_neg_l hZF hω hV carrier order generic (.existsE (.neg φ)) hφ,
    ft_holds_exists_l hZF hZFC (.neg φ) hφ]
  simp only [not_exists, ft_holds_neg_l hZF hω hV carrier order generic φ hφ, Classical.not_not]

omit hω hV carrier in
theoremₛ ft_holds_mem_l .. (r o) (i j : Fin n) :
    Ft_holds_d hZF (.mem (.bound i) (.bound j)) r o ↔ Ft_mem_d I (r i) (r j) := by
  constructor
  · rintro ⟨a, ha, cover, truth⟩
    exact ⟨a, ha, cover i, cover j, fun z hz => (truth z hz).elim fun w hw => ⟨w i, w j, hw.1 i, hw.1 j, hw.2⟩⟩
  · rintro ⟨a, ha, ar, as, truth⟩
    obtain_dep ⟨b, hb, cover⟩ := fillₛ ft_common_reps_l via [r]
    obtain_dep ⟨c, hc, hca, hcb⟩ := ft_generic_common_l order generic ha hb
    have cc : Ft_cover_d hZF c r := fun k => ft_le_trans_l hZF.1 hcb (cover k)
    refine ⟨c, hc, cc, fun z hz => ?_⟩
    obtainₛ w from ft_values_total_l hZF r cc hz
    obtain_dep ⟨x, y, hx, hy, hxy⟩ := truth.pull_l I hZF.1 hca ar as z hz
    refine ⟨w, hw, ?_⟩
    change M.mem (w i) (w j)
    exact ((r i).eval_unique_l I hZF.1 hx (hw i)) ▸ ((r j).eval_unique_l I hZF.1 hy (hw j)) ▸ hxy

end YesMetaZFC.SetTheory.Stationary
