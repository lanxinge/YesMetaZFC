import YesMetaZFC.Model.Forcing.Stage.Names
import YesMetaZFC.Model.Forcing.Stage.Reduction
import YesMetaZFC.SetTheory.Notation.Predicate

section _merged_0_Syntax
/-! # 阶段原子力迫传输的双模拟公式

正向关系在阶段像以下继承源等号力迫；反向关系使用目标等号力迫及其源约减。
两种关系都由实际原公式给出，随后通过有界分离构造内部双模拟。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable (M : SetTheory.Structure.{u})

set_predicate Eq_push_d / eq_push_m (P R z S F q s t) in M :=
  ⟪∃ p y a b, entry_sat_l(p, y, F) ∧ entry_sat_l(q, y, S) ∧ name_sat_l(P, a) ∧ name_sat_l(P, b) ∧
    nmap_sat_l(F, a, s) ∧ nmap_sat_l(F, b, t) ∧ eq_force_sat_l(P, R, z, p, a, b)⟫


set_predicate Eq_pull_d / eq_pull_m (R Q S w F p s t) in M :=
  ⟪∃ q a b, nmap_sat_l(F, s, a) ∧ nmap_sat_l(F, t, b) ∧ eq_force_sat_l(Q, S, w, q, a, b) ∧
    red_sat_l(R, Q, S, w, F, q, p)⟫


end YesMetaZFC.Model.Forcing.Internal
end _merged_0_Syntax

section _merged_1_Push
/-! # 阶段名称搬运保持等号力迫

把源等号关系搬到阶段像以下，分离为目标名称闭支撑上的实际双模拟。目标加强
先约减到源，再匹配源条目，最后返回目标共同加强；不要求阶段像稠密。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} {P R z Q S w F : M.Domain}

theorem nmap_eq_push_l (O : Cond_order_d M P R z) (L : Cond_order_d M Q S w)
    (hZF : M.Models ZF) (h : Reg_map_d M P R z Q S w F) {x y s t p q}
    (hx : Name_d M P x) (hy : Name_d M P y) (hs : Nmap_d M F x s) (ht : Nmap_d M F y t)
    (hpq : Entry_d M p q F) (he : Eq_force_d M P R z p x y) : Eq_force_d M Q S w q s t := by
  let hI : Mem_ind_d M := check_ind_l M hZF
  let hPair := KP.exists_pair (ZF.modelsKP hZF)
  have names {x a} (ha : Nmap_d M F x a) : Name_d M Q a :=
    nmap_name_l M hZF (fun b c hc => (h.domain b c hc).2.2.1) ha
  obtain_dep ⟨W, hsW, htW, hW⟩ := name_support_l M hPair (KP.exists_union (ZF.modelsKP hZF)) (names hs) (names ht)
  let ρ : Env M 5 := ((((⟨fun _ => P, fun _ => P⟩ : Env M 1).push R).push z).push S).push F
  let φ : BinarySchema 6 := {
    code := closedₛ eq_push_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨K, hK⟩ := rel_separation_l hZF φ ρ Q W
  have hk u a b : Rel_d M K u a b ↔ M.mem u Q ∧ M.mem a W ∧ M.mem b W ∧ Eq_push_d M P R z S F u a b := by
    simpa only [schema_eval, φ, eq_push_sat_l M hZF.1] using! hK u a b
  have symm {u a b} (hab : Rel_d M K u a b) : Rel_d M K u b a := by
    obtain_dep ⟨hu, ha, hb, p, v, x, y, hpv, huv, hx, hy, hxa, hyb, he⟩ := (hk u a b).mp hab
    exact (hk u b a).mpr ⟨hu, hb, ha, p, v, y, x, hpv, huv, hy, hx, hyb, hxa,
      eq_force_symm_l hZF hx hy he⟩
  have forth (u a b) (hab : Rel_d M K u a b) : Match_d M false Q S w K u a b := by
    obtain_dep ⟨hu, haW, hbW, p, v, x, y, hpv, huv, hx, hy, hxa, hyb, he⟩ := (hk u a b).mp hab
    intro c d hcd r hr hrd
    obtain_dep ⟨x', d₀, hx'd, hx'c, hdd⟩ := (nmap_entry_l M hZF.1 hI hPair hxa c d).mp hcd
    have hrv := L.trans r u v hr.1 hu (h.domain p v hpv).2.2.1 hr.2.2 huv
    obtain_dep ⟨p₀, hp₀, hr₀⟩ := reg_reduce_below_l O L h hr.1 hr.2.1 hpv hrv
    obtain_dep ⟨p₁, hp₁, hp₁d, hr₁⟩ := red_refine_l O L h hr.1 hp₀.1 hp₀.2.1 hr₀ hdd hrd
    have hp₁p := below_trans_l O (h.domain p v hpv).1 hp₁ hp₀
    obtain_dep ⟨p₂, y', e₀, hp₂, hy'e, hp₂e, hxy⟩ :=
      ((eq_force_unfold_l M hZF hx hy).mp he).2.1 x' d₀ hx'd p₁ hp₁p hp₁d
    obtain_dep ⟨b', hy'b⟩ := nmap_exists_l M hZF F y'
    have he₀ := (name_entry_l M hy hy'e).2
    have he₀z : e₀ ≠ z := fun hz => hp₂.2.1 (O.zero p₂ hp₂.1 (hz ▸ hp₂e))
    obtain ⟨e, he₀e⟩ := h.total e₀ he₀ he₀z
    obtain ⟨v₂, hp₂v⟩ := h.total p₂ hp₂.1 hp₂.2.1
    obtain_dep ⟨j, hj, hjv⟩ := hr₁ p₂ v₂ hp₂v hp₂.2.2
    have hb'e := (nmap_entry_l M hZF.1 hI hPair hyb b' e).mpr ⟨y', e₀, hy'e, hy'b, he₀e⟩
    have hje := L.trans j v₂ e hj.1 (h.domain p₂ v₂ hp₂v).2.2.1 (h.domain e₀ e he₀e).2.2.1
      hjv (h.mono p₂ e₀ v₂ e hp₂v he₀e hp₂e)
    exact_pack ⟨j, b', e, hj, hb'e, hje, (hk j c b').mpr
      ⟨hj.1, (supp_entry_l M hW haW hcd).1, (supp_entry_l M hW hbW hb'e).1,
        p₂, v₂, x', y', hp₂v, hjv, (name_entry_l M hx hx'd).1, (name_entry_l M hy hy'e).1,
        hx'c, hy'b, hxy⟩⟩
  have hq := (h.domain p q hpq).2.2
  refine ⟨hq.1, K, ?_, (hk q s t).mpr ⟨hq.1, hsW, htW,
    p, q, x, y, hpq, L.refl q hq.1, hx, hy, hs, ht, he⟩⟩
  intro u a b hab
  refine ⟨forth u a b hab, ?_⟩
  intro c d hcd r hr hrd
  obtain_dep ⟨j, e, f, hj, hef, hjf, hce⟩ := forth u b a (symm hab) c d hcd r hr hrd
  exact_pack ⟨j, e, f, hj, hef, hjf, symm hce⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_Push

section _merged_2_Pull
/-! # 完全嵌入下等号力迫的反射

目标等号力迫与源约减共同定义内部双模拟。目标匹配条目后，重新选择同时位于
旧源条件与新标签以下的约减，得到源双模拟的实际匹配见证。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} {P R z Q S w F : M.Domain}

/-- 目标等号力迫在它的每个源约减上反射；不要求目标条件属于阶段像。 -/
theorem nmap_eq_pull_l (O : Cond_order_d M P R z) (L : Cond_order_d M Q S w)
    (hZF : M.Models ZF) (h : Reg_map_d M P R z Q S w F) {x y s t p q}
    (hx : Name_d M P x) (hy : Name_d M P y) (hs : Nmap_d M F x s) (ht : Nmap_d M F y t)
    (hp : M.mem p P) (hr : Red_d M R Q S w F q p) (he : Eq_force_d M Q S w q s t) :
    Eq_force_d M P R z p x y := by
  let hI : Mem_ind_d M := check_ind_l M hZF
  let hPair := KP.exists_pair (ZF.modelsKP hZF)
  have names {x a} (ha : Nmap_d M F x a) : Name_d M Q a :=
    nmap_name_l M hZF (fun b c hc => (h.domain b c hc).2.2.1) ha
  obtain_dep ⟨W, hxW, hyW, hW⟩ := name_support_l M hPair (KP.exists_union (ZF.modelsKP hZF)) hx hy
  let ρ : Env M 5 := ((((⟨fun _ => R, fun _ => R⟩ : Env M 1).push Q).push S).push w).push F
  let φ : BinarySchema 6 := {
    code := closedₛ eq_pull_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨K, hK⟩ := rel_separation_l hZF φ ρ P W
  have hk u a b : Rel_d M K u a b ↔ M.mem u P ∧ M.mem a W ∧ M.mem b W ∧ Eq_pull_d M R Q S w F u a b := by
    simpa only [schema_eval, φ, eq_pull_sat_l M hZF.1] using! hK u a b
  have symm {u a b} (hab : Rel_d M K u a b) : Rel_d M K u b a := by
    obtain_dep ⟨hu, ha, hb, v, x, y, hax, hby, he, hr⟩ := (hk u a b).mp hab
    exact (hk u b a).mpr ⟨hu, hb, ha, v, y, x, hby, hax,
      eq_force_symm_l hZF (names hax) (names hby) he, hr⟩
  have forth (u a b) (hab : Rel_d M K u a b) : Match_d M false P R z K u a b := by
    obtain_dep ⟨_, haW, hbW, v, x, y, hax, hby, he, hred⟩ := (hk u a b).mp hab
    intro c d hcd r hr hrd
    have hd := (supp_entry_l M hW haW hcd).2
    have hdz : d ≠ z := fun hz => hr.2.1 (O.zero r hr.1 (hz ▸ hrd))
    obtain_dep ⟨d', hdd⟩ := h.total d hd hdz
    obtain_dep ⟨c', hcc⟩ := nmap_exists_l M hZF F c
    have hc'x := (nmap_entry_l M hZF.1 hI hPair hax c' d').mpr ⟨c, d, hcd, hcc, hdd⟩
    obtain ⟨v₀, hrv⟩ := h.total r hr.1 hr.2.1
    obtain_dep ⟨a₀, ha₀, ha₀v⟩ := hred r v₀ hrv hr.2.2
    have ha₀d := L.trans a₀ v₀ d' ha₀.1 (h.domain r v₀ hrv).2.2.1 (h.domain d d' hdd).2.2.1
      ha₀v (h.mono r d v₀ d' hrv hdd hrd)
    obtain_dep ⟨a₁, e', f', ha₁, he'f, ha₁f, hce⟩ :=
      ((eq_force_unfold_l M hZF (names hax) (names hby)).mp he).2.1 c' d' hc'x a₀ ha₀ ha₀d
    obtain_dep ⟨e, f, hef, hee, hff⟩ := (nmap_entry_l M hZF.1 hI hPair hby e' f').mp he'f
    have ha₁v := L.trans a₁ a₀ v₀ ha₁.1 ha₀.1 (h.domain r v₀ hrv).2.2.1 ha₁.2.2 ha₀v
    obtain_dep ⟨p₀, hp₀, hred₀⟩ := reg_reduce_below_l O L h ha₁.1 ha₁.2.1 hrv ha₁v
    obtain_dep ⟨p₁, hp₁, hp₁f, hred₁⟩ := red_refine_l O L h ha₁.1 hp₀.1 hp₀.2.1 hred₀ hff ha₁f
    exact_pack ⟨p₁, e, f, below_trans_l O hr.1 hp₁ hp₀, hef, hp₁f,
      (hk p₁ c e).mpr ⟨hp₁.1, (supp_entry_l M hW haW hcd).1, (supp_entry_l M hW hbW hef).1,
        a₁, c', e', hcc, hee, hce, hred₁⟩⟩
  refine ⟨hp, K, ?_, (hk p x y).mpr ⟨hp, hxW, hyW, q, s, t, hs, ht, he, hr⟩⟩
  intro u a b hab
  refine ⟨forth u a b hab, ?_⟩
  intro c d hcd r hr hrd
  obtain_dep ⟨j, e, f, hj, hef, hjf, hce⟩ := forth u b a (symm hab) c d hcd r hr hrd
  exact_pack ⟨j, e, f, hj, hef, hjf, symm hce⟩

/-- 名称搬运在阶段像上精确保留并反射原等号力迫。 -/
theorem nmap_eq_l (O : Cond_order_d M P R z) (L : Cond_order_d M Q S w)
    (hZF : M.Models ZF) (h : Reg_map_d M P R z Q S w F) {x y s t p q}
    (hx : Name_d M P x) (hy : Name_d M P y) (hs : Nmap_d M F x s) (ht : Nmap_d M F y t)
    (hpq : Entry_d M p q F) : Eq_force_d M P R z p x y ↔ Eq_force_d M Q S w q s t :=
  ⟨nmap_eq_push_l O L hZF h hx hy hs ht hpq,
    nmap_eq_pull_l O L hZF h hx hy hs ht (h.domain p q hpq).1 (red_image_l L h hpq)⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_2_Pull
