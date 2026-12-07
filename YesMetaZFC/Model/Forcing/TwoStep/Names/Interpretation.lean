import YesMetaZFC.Model.Forcing.TwoStep.Names.Recursion
import YesMetaZFC.Model.Forcing.Stage.NameMap.Construction
import YesMetaZFC.Model.Forcing.TwoStep.Order
import YesMetaZFC.SetTheory.Notation.Predicate

section _merged_0_Construction
/-! # 原模型内两步名称转换的实际存在性

按源条目收集递归图，以规范名称配对替换有效条目并加入新根。原 ZF 已足够；
第一阶段名称性由实际二步条件的坐标规格及内部条目归纳推出。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable (M : SetTheory.Structure.{u})

private set_predicate Curry_wit_d / curry_wit_m (B H v w) in M :=
  ⟪∃ a c u p s k, kpair_sat_l(v, a, c) ∧ kpair_sat_l(c, p, s) ∧ entry_sat_l(a, u, H) ∧
    nkpair_sat_l(B, u, s, k) ∧ kpair_sat_l(w, k, p)⟫


private theorem curry_image_l (hZF : M.Models ZF) (B C H x : M.Domain)
    (hd : ∀ a c, Entry_d M a c x → ∃ u, Entry_d M a u H)
    (hf : ∀ a u v, Entry_d M a u H → Entry_d M a v H → u = v) :
    ∃ t, ∀ v, M.mem v t ↔ ∃ a c u p s k, Entry_d M a c x ∧ M.mem c C ∧ KPair_d M c p s ∧
      Entry_d M a u H ∧ Nkpair_d M B u s k ∧ KPair_d M v k p := by
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  let ρ : Env M 1 := ⟨fun _ => C, fun _ => C⟩
  let φ : UnarySchema 1 := {
    code := closedₛ .existsE (.existsE (.existsE (.existsE
      (.conj (kpair_m (.bound 4) (.bound 3) (.bound 2))
        (.conj (.mem (.bound 2) (.bound 5)) (kpair_m (.bound 2) (.bound 1) .newest)))))) }
  have hφ v : φ.denote ρ v ↔ ∃ a c p s, KPair_d M v a c ∧ M.mem c C ∧ KPair_d M c p s := by
    simp only [schema_eval, φ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, kpair_sat_l M hZF.1]
    rfl
  obtain_dep ⟨D, hD⟩ := ZF.separation_exists_d hZF φ ρ x
  let η : Env M 2 := (⟨fun _ => B, fun _ => B⟩ : Env M 1).push H
  let ψ : BinarySchema 2 := { code := closedₛ curry_wit_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have hψ v w : ψ.denote η v w ↔ Curry_wit_d M B H v w := readₛ curry_wit_sat_l M hZF.1 ((η.push v).push w) _ _ _ _
  obtain ⟨t, ht⟩ := ZF.exists_functionalImageOn hZF ψ η D (fun v hv => by
    obtain_dep ⟨hvx, hvc⟩ := (hD v).mp hv
    obtain_dep ⟨a, c, p, s, hac, _, hcp⟩ := (hφ v).mp hvc
    obtain_dep ⟨u, hau⟩ := hd a c ⟨v, hac, hvx⟩
    obtain_dep ⟨k, hk⟩ := nkpair_l M hZF B u s
    obtain_dep ⟨w, hw⟩ := I.total k p
    exact ⟨w, (hψ v w).mpr ⟨a, c, u, p, s, k, hac, hcp, hau, hk, hw⟩⟩) (by
      intro v _ w w' hw hw'
      obtain_dep ⟨a, c, u, p, s, k, hac, hcp, hau, hk, hw⟩ := (hψ v w).mp hw
      obtain_dep ⟨a', c', u', p', s', k', hac', hcp', hau', hk', hw'⟩ := (hψ v w').mp hw'
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hac hac'
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hcp hcp'
      have he := hf _ _ _ hau hau'
      subst u'
      have he := nkpair_unique_l M hZF.1 hk hk'
      subst k'
      exact kpair_unique_l M hZF.1 hw hw')
  refine ⟨t, fun v => (ht v).trans ?_⟩
  constructor
  · rintro ⟨w, hwD, hv⟩
    obtain_dep ⟨hwx, hwc⟩ := (hD w).mp hwD
    obtain_dep ⟨a, c, u, p, s, k, hac, hcp, hau, hk, hv⟩ := (hψ w v).mp hv
    obtain_dep ⟨a', c', _, _, hac', hc', _⟩ := (hφ w).mp hwc
    have hc : M.mem c C := (kpair_injective_l M hac hac').2.symm ▸ hc'
    exact_pack ⟨a, c, u, p, s, k, ⟨w, hac, hwx⟩, hc, hcp, hau, hk, hv⟩
  · rintro ⟨a, c, u, p, s, k, ⟨w, hac, hwx⟩, hc, hcp, hau, hk, hv⟩
    exact ⟨w, (hD w).mpr ⟨hwx, (hφ w).mpr ⟨a, c, p, s, hac, hc, hcp⟩⟩,
      (hψ w v).mpr ⟨a, c, u, p, s, k, hac, hcp, hau, hk, hv⟩⟩

private theorem curry_collect_l (hZF : M.Models ZF) (B C x : M.Domain)
    (h : ∀ a c, Entry_d M a c x → ∃ t, Curry_d M B C a t) :
    ∃ D, (∀ H, M.mem H D → Curry_graph_d M B C H) ∧
      ∀ a c, Entry_d M a c x → ∃ H t, M.mem H D ∧ Entry_d M a t H := by
  obtain_dep ⟨A, hA⟩ := entry_domain_l M hZF x
  let ρ : Env M 2 := (⟨fun _ => B, fun _ => B⟩ : Env M 1).push C
  let φ : BinarySchema 2 := {
    code := closedₛ .conj (curry_graph_m (.bound 3) (.bound 2) .newest) (.existsE (entry_m (.bound 2) .newest (.bound 1))) }
  have hφ a H : φ.denote ρ a H ↔ Curry_graph_d M B C H ∧ ∃ t, Entry_d M a t H := by
    simp only [schema_eval, φ, Formula.satisfies_conj_iff, Formula.satisfies_exists_iff,
      curry_graph_sat_l M hZF.1, entry_sat_l M hZF.1]
    rfl
  obtain ⟨D₀, hd⟩ := ZF.collection_exists_d hZF φ ρ A (fun a ha => by
    obtain_dep ⟨c, hac⟩ := (hA a).mp ha
    obtain_dep ⟨t, H, hH, ht⟩ := h a c hac
    exact ⟨H, (hφ a H).mpr ⟨hH, t, ht⟩⟩)
  let ψ : UnarySchema 2 := { code := closedₛ curry_graph_m (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨D, hD'⟩ := ZF.separation_exists_d hZF ψ ρ D₀
  have hD H : M.mem H D ↔ M.mem H D₀ ∧ Curry_graph_d M B C H :=
    (hD' H).trans (and_congr_right fun _ => readₛ curry_graph_sat_l M hZF.1 (ρ.push H) _ _ _)
  refine ⟨D, fun H hH => ((hD H).mp hH).2, fun a c hac => ?_⟩
  obtain_dep ⟨H, hH, hφH⟩ := hd a ((hA a).mpr ⟨c, hac⟩)
  obtain_dep ⟨hH', t, ht⟩ := (hφ a H).mp hφH
  exact ⟨H, t, (hD H).mpr ⟨hH, hH'⟩, ht⟩

theorem curry_exists_l (hZF : M.Models ZF) (B C x : M.Domain) : ∃ t, Curry_d M B C x t := by
  let hI : Mem_ind_d M := check_ind_l M hZF
  let ρ : Env M 2 := (⟨fun _ => B, fun _ => B⟩ : Env M 1).push C
  let φ : UnarySchema 2 := { code := closedₛ .existsE (curry_m (.bound 3) (.bound 2) (.bound 1) .newest) }
  have hφ x : φ.denote ρ x ↔ ∃ t, Curry_d M B C x t := by
    simp only [schema_eval, φ, Formula.satisfies_exists_iff, curry_sat_l M hZF.1]
    rfl
  apply (hφ x).mp
  apply entry_ind_l hI φ ρ
  intro x ih
  apply (hφ x).mpr
  obtain_dep ⟨D, hD, hd⟩ := curry_collect_l M hZF B C x (fun a c hac => (hφ a).mp (ih a c hac))
  obtain_dep ⟨H, hH⟩ := KP.exists_union (ZF.modelsKP hZF) D
  have hg := curry_union_l M hZF.1 hI hD hH
  have ht a c (hac : Entry_d M a c x) : ∃ u, Entry_d M a u H := by
    obtain_dep ⟨J, u, hJ, hau⟩ := hd a c hac
    exact ⟨u, (entry_union_l M hH a u).mpr ⟨J, hJ, hau⟩⟩
  obtain_dep ⟨t, hImage⟩ := curry_image_l M hZF B C H x ht
    (fun a u v hu hv => curry_unique_l M hZF.1 hI B C a u v ⟨H, hg, hu⟩ ⟨H, hg, hv⟩)
  exact ⟨t, curry_adjoin_l M hZF.1 hI (KP.exists_pair (ZF.modelsKP hZF))
    (KP.exists_union (ZF.modelsKP hZF)) hg ⟨ht, hImage⟩⟩

theorem curry_name_l (hZF : M.Models ZF) {B C : M.Domain}
    (hC : ∀ c p s, M.mem c C → KPair_d M c p s → M.mem p B ∧ Name_d M B s)
    {x t} (h : Curry_d M B C x t) : Name_d M B t := by
  let ρ : Env M 2 := (⟨fun _ => B, fun _ => B⟩ : Env M 1).push C
  let φ : UnarySchema 2 := {
    code := closedₛ .forallE (.imp (curry_m (.bound 3) (.bound 2) (.bound 1) .newest) (name_m (.bound 3) .newest)) }
  have hφ x : φ.denote ρ x ↔ ∀ t, Curry_d M B C x t → Name_d M B t := by
    simp only [schema_eval, φ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      curry_sat_l M hZF.1, name_sat_l M hZF.1]
    rfl
  have hall := entry_ind_l (check_ind_l M hZF) φ ρ (fun x ih => (hφ x).mpr (by
    intro t ht
    apply (name_unfold_l M (name_ops_l M hZF) B t).mpr
    intro v hv
    obtain_dep ⟨a, c, u, p, s, k, hac, hc, hcp, hau, hk, hv⟩ := (curry_mem_l M hZF.1 (check_ind_l M hZF) ht v).mp hv
    have hn := (hφ a).mp (ih a c hac) u hau
    exact ⟨k, p, hv, (hC c p s hc hcp).1, nkpair_name_l M hZF hn (hC c p s hc hcp).2 hk⟩))
  exact (hφ x).mp (hall x) t h

/-- 实际二步条件规格自动提供转换后的第一阶段名称及唯一性。 -/
theorem two_step_curry_l (hZF : M.Models ZF) {B R z b A T W C S}
    (h : Two_step_d M B R z b A T W C S) (x : M.Domain) :
    ∃ t, Curry_d M B C x t ∧ Name_d M B t ∧ ∀ s, Curry_d M B C x s → s = t := by
  obtain_dep ⟨t, ht⟩ := curry_exists_l M hZF B C x
  refine ⟨t, ht, curry_name_l M hZF ?_ ht,
    fun s hs => curry_unique_l M hZF.1 (check_ind_l M hZF) B C x s t hs ht⟩
  intro c p s hc hcp
  obtain_dep ⟨hs, hp, _⟩ := (two_step_mem_l h hcp).mp hc
  exact ⟨hp.1, W, hs, h.closed⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_Construction

section _merged_1_Interpretation
/-! # 两步名称转换后的第二阶段名称性

对原名称闭支撑上的转换值作实际替换，并把值域解释成第一扩张内的支撑集。
条目的标签属于第二阶段条件集，由首阶段成员力迫及真值定理验证。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} {B R z b A T W C S : M.Domain} {U : M.Domain → Prop}
variable (O : Cond_order_d M B R z) (hZF : M.Models ZF) (hU : Generic_d M B R z U)
local_alias "E" => extension_l M hZF B R z U
include O hZF hU

/-- 第一阶段解释精确展开转换名称的成员，包括被接受的第一坐标及第二坐标解释。 -/
theorem curry_val_mem_l (h : Two_step_d M B R z b A T W C S)
    {x t} (ht : Curry_d M B C x t) {v r : (E).Domain} (hv : Qval_d M B R z U t v) :
    r ∈ v ↔ ∃ a c y p s u q, Entry_d M a c x ∧ M.mem c C ∧ KPair_d M c p s ∧ U p ∧
      Curry_d M B C a y ∧ Qval_d M B R z U y u ∧ Qval_d M B R z U s q ∧ KPair_d E r u q := by
  have coeff c p s (hc : M.mem c C) (hcp : KPair_d M c p s) : M.mem p B ∧ Name_d M B s := by
    obtain_dep ⟨hs, hp, _⟩ := (two_step_mem_l h hcp).mp hc
    exact ⟨hp.1, W, hs, h.closed⟩
  constructor
  · intro hr
    obtain_dep ⟨k, p, hkp, hp, hkr⟩ := (qval_mem_l O hZF hU hv).mp hr
    obtain_dep ⟨a, c, y, s, hac, hc, hcp, hay, hk⟩ :=
      (curry_entry_l M hZF.1 (check_ind_l M hZF) (KP.exists_pair (ZF.modelsKP hZF)) ht k p).mp hkp
    obtain_dep ⟨u, hyu⟩ := name_value_l (R := R) (z := z) (U := U) (curry_name_l M hZF coeff hay)
    obtain_dep ⟨q, hsq⟩ := name_value_l (R := R) (z := z) (U := U) (coeff c p s hc hcp).2
    exact_pack ⟨a, c, y, p, s, u, q, hac, hc, hcp, hp, hay, hyu, hsq, nkpair_val_l O hZF hU hk hyu hsq hkr⟩
  · rintro ⟨a, c, y, p, s, u, q, hac, hc, hcp, hp, hay, hyu, hsq, hr⟩
    obtain_dep ⟨k, hk⟩ := nkpair_l M hZF B y s
    obtain_dep ⟨r', hkr⟩ := name_value_l (R := R) (z := z) (U := U)
      (nkpair_name_l M hZF (qval_name_l hyu) (qval_name_l hsq) hk)
    have he := kpair_unique_l E (extension_ext_l O hZF hU) (nkpair_val_l O hZF hU hk hyu hsq hkr) hr
    exact (qval_mem_l O hZF hU hv).mpr ⟨k, p,
      (curry_entry_l M hZF.1 (check_ind_l M hZF) (KP.exists_pair (ZF.modelsKP hZF)) ht k p).mpr
        ⟨a, c, y, s, hac, hc, hcp, hay, hk⟩, hp, he ▸ hkr⟩

theorem curry_val_entry_l (h : Two_step_d M B R z b A T W C S)
    {x t} (ht : Curry_d M B C x t) {v u q : (E).Domain} (hv : Qval_d M B R z U t v) :
    Entry_d E u q v ↔ ∃ a c y p s, Entry_d M a c x ∧ M.mem c C ∧ KPair_d M c p s ∧ U p ∧
      Curry_d M B C a y ∧ Qval_d M B R z U y u ∧ Qval_d M B R z U s q := by
  constructor
  · rintro ⟨r, hr, hrv⟩
    obtain_dep ⟨a, c, y, p, s, u', q', hac, hc, hcp, hp, hay, hyu, hsq, hr'⟩ :=
      (curry_val_mem_l O hZF hU h ht hv).mp hrv
    obtain ⟨rfl, rfl⟩ := kpair_injective_l E hr hr'
    exact_pack ⟨a, c, y, p, s, hac, hc, hcp, hp, hay, hyu, hsq⟩
  · rintro ⟨a, c, y, p, s, hac, hc, hcp, hp, hay, hyu, hsq⟩
    obtain_dep ⟨r, hr⟩ := (kpair_interpretation_l E (extension_ext_l O hZF hU) (internal_pair_l O hZF hU)).total u q
    exact ⟨r, hr, (curry_val_mem_l O hZF hU h ht hv).mpr ⟨a, c, y, p, s, u, q, hac, hc, hcp, hp, hay, hyu, hsq, hr⟩⟩

/-- 任意二步名称转换后，在第一泛型扩张内实际成为第二阶段名称。 -/
theorem curry_second_name_l (h : Two_step_d M B R z b A T W C S)
    {x t} (hx : Name_d M C x) (ht : Curry_d M B C x t) {Q v : (E).Domain}
    (hA : Qval_d M B R z U A Q) (hv : Qval_d M B R z U t v) : Name_d E Q v := by
  have coeff c p s (hc : M.mem c C) (hcp : KPair_d M c p s) : M.mem p B ∧ Name_d M B s := by
    obtain_dep ⟨hs, hp, _⟩ := (two_step_mem_l h hcp).mp hc
    exact ⟨hp.1, W, hs, h.closed⟩
  have name {y u} (hu : Curry_d M B C y u) : Name_d M B u := curry_name_l M hZF coeff hu
  obtain_dep ⟨W₀, hxW, hW⟩ := hx
  let ρ : Env M 2 := (⟨fun _ => B, fun _ => B⟩ : Env M 1).push C
  let φ : BinarySchema 2 := { code := closedₛ curry_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have hφ y u : φ.denote ρ y u ↔ Curry_d M B C y u := readₛ curry_sat_l M hZF.1 ((ρ.push y).push u) _ _ _ _
  obtain ⟨D, hD'⟩ := ZF.exists_functionalImageOn hZF φ ρ W₀ (fun y _ => by
    obtain_dep ⟨u, hu⟩ := curry_exists_l M hZF B C y
    exact ⟨u, (hφ y u).mpr hu⟩)
    (fun y _ u a hu ha => curry_unique_l M hZF.1 (check_ind_l M hZF) B C y u a ((hφ y u).mp hu) ((hφ y a).mp ha))
  have hD u : M.mem u D ↔ ∃ y, M.mem y W₀ ∧ Curry_d M B C y u := by
    rw [hD' u]
    exact exists_congr fun y => and_congr_right fun _ => hφ y u
  let δ : Env M 0 := ⟨Fin.elim0, fun _ => B⟩
  let ψ : BinarySchema 0 := { code := .truth }
  have hψ u p : ψ.denote δ u p := True.intro
  obtain_dep ⟨Z, hZ, _, hZE⟩ := name_comp_l M hZF ψ δ B D (fun u hu => by
    obtain_dep ⟨y, _, hyu⟩ := (hD u).mp hu
    exact name hyu)
  obtain_dep ⟨Y, hY⟩ := name_value_l (R := R) (z := z) (U := U) hZ
  have cover {y u} {a : (E).Domain} (hy : M.mem y W₀) (hu : Curry_d M B C y u)
      (ha : Qval_d M B R z U u a) : a ∈ Y := by
    obtain_dep ⟨p, hp⟩ := hU.inhabited
    exact (qval_mem_l O hZF hU hY).mpr ⟨u, p,
      (hZE u p).mpr ⟨(hD u).mpr ⟨y, hy, hu⟩, (hU.proper p hp).1, hψ u p⟩, hp, ha⟩
  refine ⟨Y, cover hxW ht hv, fun a ha r hra => ?_⟩
  obtain_dep ⟨u, p, hup, _, hua⟩ := (qval_mem_l O hZF hU hY).mp ha
  obtain_dep ⟨y, hyW, hyu⟩ := (hD u).mp ((hZE u p).mp hup).1
  obtain_dep ⟨c, d, u₀, p, s, v₀, q, hcd, hdC, hdp, hp, hcu, hv₀, hq, hr⟩ :=
    (curry_val_mem_l O hZF hU h hyu hua).mp hra
  have hm := ((two_step_mem_l h hdp).mp hdC).2.2
  exact ⟨v₀, q, hr,
    cover (supp_entry_l M hW hyW hcd).1 hcu hv₀,
    (qval_mem_forcing_l O hZF hU hq hA).mp ⟨p, hp, hm⟩⟩

omit hU in
/-- 一次取得唯一转换名称及其对全部首阶段泛型的第二阶段名称证书。 -/
theorem two_step_name_l (h : Two_step_d M B R z b A T W C S) {x} (hx : Name_d M C x) :
    ∃ t, Curry_d M B C x t ∧ Name_d M B t ∧ (∀ s, Curry_d M B C x s → s = t) ∧
      ∀ V, Generic_d M B R z V → ∀ Q v : (extension_l M hZF B R z V).Domain,
        Qval_d M B R z V A Q → Qval_d M B R z V t v → Name_d (extension_l M hZF B R z V) Q v := by
  obtain_dep ⟨t, ht, htN, hu⟩ := two_step_curry_l M hZF h x
  exact ⟨t, ht, htN, hu, fun V hV _ _ hA hv => curry_second_name_l O hZF hV h hx ht hA hv⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_Interpretation
