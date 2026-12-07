import YesMetaZFC.Model.Forcing.Stage.Extension
import YesMetaZFC.Model.Forcing.Stage.Transport
import YesMetaZFC.Model.Forcing.CCC.Basic
import YesMetaZFC.Model.Forcing.Proper.Base
import YesMetaZFC.SetTheory.HereditaryCover
import YesMetaZFC.SetTheory.FinitaryTrace
import YesMetaZFC.Model.SetTheory.Reflection.RankSkolem

/-! # 稠密嵌入与稠密子偏序的泛型扩张同构

建立阶段完全嵌入附带稠密性（`Dense_embed_d`）时的完整性质：
1. 泛型滤子在前推 `Push_generic_d` 与回拉 `Pull_generic_d` 之间一一对应；
2. 任意目标名称均可沿稠密回拉关系等价地改写为源名称，从而规范扩张嵌入双射同构；
3. 条件域中的任意稠密子集及其诱导序关系继承 `Cond_order_d`、内部可数链条件
   `Ccc_d` 与 club 主条件 `Proper_d`。
-/

namespace YesMetaZFC.SetTheory.Pmax.Prep
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
universe u

variable (M : Structure.{u})

/-- 带像稠密性的完全嵌入：每个目标正条件都有位于某个源条件像以下的加强。 -/
structure Dense_embed_d (P R z Q S w F : M.Domain) : Prop where
  embed : Reg_embed_d M P R z Q S w F
  dense : ∀ q, M.mem q Q → q ≠ w → ∃ p y, M.mem p P ∧ p ≠ z ∧ Entry_d M p y F ∧ Below_d M Q S w y q

/-- 源泛型滤子沿嵌入像向上封闭为目标泛型滤子。 -/
noncomputable def Push_generic_d (F Q S : M.Domain) (G : M.Domain → Prop) (q : M.Domain) : Prop :=
  M.mem q Q ∧ ∃ p y, G p ∧ Entry_d M p y F ∧ Entry_d M y q S

section GenericTransfer
variable {M} {P R z Q S w F : M.Domain}

/-- 稠密嵌入将源泛型滤子推前为目标泛型滤子，并与回拉互逆。 -/
theorem dense_push_generic_l (_O : Cond_order_d M P R z) (L : Cond_order_d M Q S w)
    (hZF : M.Models ZF) (h : Dense_embed_d M P R z Q S w F)
    {G : M.Domain → Prop} (hG : Generic_d M P R z G) :
    Generic_d M Q S w (Push_generic_d M F Q S G) ∧
      ∀ p, Pull_generic_d M F (Push_generic_d M F Q S G) p ↔ G p := by
  let V := Push_generic_d M F Q S G
  have hV : Generic_d M Q S w V := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro q ⟨hqQ, p, y, hpG, hpy, hyq⟩
      refine ⟨hqQ, fun hqw => ?_⟩
      have hne := (h.embed.domain p y hpy).2.2.2
      exact hne (L.zero y (h.embed.domain p y hpy).2.2.1 (hqw ▸ hyq))
    · obtain_dep ⟨p, hpG⟩ := hG.inhabited
      obtain_dep ⟨hpP, hpz⟩ := hG.proper p hpG
      obtain_dep ⟨y, hpy⟩ := h.embed.total p hpP hpz
      have hy := h.embed.domain p y hpy
      exact_pack ⟨y, hy.2.2.1, p, y, hpG, hpy, L.refl y hy.2.2.1⟩
    · rintro q r ⟨hqQ, p, y, hpG, hpy, hyq⟩ hrQ hqr
      exact_pack ⟨hrQ, p, y, hpG, hpy, L.trans y q r (h.embed.domain p y hpy).2.2.1 hqQ hrQ hyq hqr⟩
    · rintro q₁ q₂ ⟨hq₁, p₁, y₁, hp₁, hpy₁, hyq₁⟩ ⟨hq₂, p₂, y₂, hp₂, hpy₂, hyq₂⟩
      obtain_dep ⟨r, hrG, hrp₁, hrp₂⟩ := hG.directed p₁ p₂ hp₁ hp₂
      obtain_dep ⟨hrP, hrz⟩ := hG.proper r hrG
      obtain_dep ⟨y, hry⟩ := h.embed.total r hrP hrz
      have hy := h.embed.domain r y hry
      exact ⟨y, ⟨hy.2.2.1, r, y, hrG, hry, L.refl y hy.2.2.1⟩,
        L.trans y y₁ q₁ hy.2.2.1 (h.embed.domain p₁ y₁ hpy₁).2.2.1 hq₁
          ((h.embed.order r p₁ y y₁ hry hpy₁).mpr hrp₁) hyq₁,
        L.trans y y₂ q₂ hy.2.2.1 (h.embed.domain p₂ y₂ hpy₂).2.2.1 hq₂
          ((h.embed.order r p₂ y y₂ hry hpy₂).mpr hrp₂) hyq₂⟩
    · rintro q ⟨hqQ, p, y, hpG, hpy, hyq⟩ D hd
      let ρ : Env M 6 := ((((⟨fun _ => Q, fun _ => Q⟩ : Env M 1).push w).push z).push F).push D |>.push S
      let φ : UnarySchema 6 := {
        code := closedₛ .conj (.neg (Formula.extensionalEq .newest (.bound 4)))
          (.existsE (.existsE (.conj (entry_m (.bound 2) (.bound 1) (.bound 5))
            (.conj (.mem .newest (.bound 4)) (.conj (.mem .newest (.bound 8))
              (.conj (.neg (Formula.extensionalEq .newest (.bound 7)))
                (entry_m (.bound 1) .newest (.bound 3)))))))) }
      have hφ a : φ.denote ρ a ↔ a ≠ z ∧
          ∃ b c, Entry_d M a b F ∧ M.mem c D ∧ M.mem c Q ∧ c ≠ w ∧ Entry_d M b c S := by
        simp only [schema_eval, φ, Formula.satisfies_conj_iff, Formula.satisfies_neg_iff,
          Formula.satisfies_extensionalEq_iff_eq hZF.1, Formula.satisfies_exists_iff,
          entry_sat_l M hZF.1, Formula.satisfies_mem_iff, Definitional.Term.eval_newest]
        rfl
      obtain_dep ⟨E, hE⟩ := ZF.separation_exists_d hZF φ ρ P
      have specE a : M.mem a E ↔ M.mem a P ∧ a ≠ z ∧
          ∃ b c, Entry_d M a b F ∧ M.mem c D ∧ M.mem c Q ∧ c ≠ w ∧ Entry_d M b c S :=
        (hE a).trans (and_congr_right fun _ => hφ a)
      have denseE : Dense_d M P R z (fun a => M.mem a E) p := by
        intro r hr
        obtain_dep ⟨u, hru⟩ := h.embed.total r hr.1 hr.2.1
        have hu := h.embed.domain r u hru
        obtain_dep ⟨c, hc, hcD⟩ := hd u ⟨hu.2.2.1, hu.2.2.2, L.trans u y q hu.2.2.1
          (h.embed.domain p y hpy).2.2.1 hqQ ((h.embed.order r p u y hru hpy).mpr hr.2.2) hyq⟩
        obtain_dep ⟨a, v, haP, haz, hav, hvc⟩ := h.dense c hc.1 hc.2.1
        obtain_dep ⟨b, hba, hbr⟩ := (h.embed.compat a r v u hav hru).mp
          ⟨v, ⟨(h.embed.domain a v hav).2.2.1, (h.embed.domain a v hav).2.2.2,
              L.refl v (h.embed.domain a v hav).2.2.1⟩,
            L.trans v c u (h.embed.domain a v hav).2.2.1 hc.1 hu.2.2.1 hvc.2.2 hc.2.2⟩
        obtain ⟨w₀, hbw₀⟩ := h.embed.total b hba.1 hba.2.1
        have hw₀ := h.embed.domain b w₀ hbw₀
        exact ⟨b, ⟨hba.1, hba.2.1, hbr⟩, (specE b).mpr
          ⟨hba.1, hba.2.1, w₀, c, hbw₀, hcD, hc.1, hc.2.1,
            L.trans w₀ v c hw₀.2.2.1 (h.embed.domain a v hav).2.2.1 hc.1
              ((h.embed.order b a w₀ v hbw₀ hav).mpr hba.2.2) hvc.2.2⟩⟩
      obtain_dep ⟨a, haG, haE⟩ := hG.meets p hpG E denseE
      obtain_dep ⟨_, _, b, c, hab, hcD, hcQ, _, hbc⟩ := (specE a).mp haE
      exact ⟨c, ⟨hcQ, a, b, haG, hab, hbc⟩, hcD⟩
  refine ⟨hV, fun p => ⟨?_, ?_⟩⟩
  · rintro ⟨q, hpq, _, r, y, hrG, hry, hyq⟩
    have hr := hG.proper r hrG
    have hxy := h.embed.order r p y q hry hpq
    exact hG.upward r p hrG (h.embed.domain p q hpq).1 (hxy.mp hyq)
  · intro hpG
    have hp := hG.proper p hpG
    obtain_dep ⟨q, hpq⟩ := h.embed.total p hp.1 hp.2
    have hq := h.embed.domain p q hpq
    exact_pack ⟨q, hpq, hq.2.2.1, p, q, hpG, hpq, L.refl q hq.2.2.1⟩

/-- 若目标滤子 `V` 泛型，则从回拉 `Pull_generic_d` 推回后恰为原滤子 `V`。 -/
theorem dense_pull_push_l (_O : Cond_order_d M P R z) (L : Cond_order_d M Q S w)
    (hZF : M.Models ZF) (h : Dense_embed_d M P R z Q S w F)
    {V : M.Domain → Prop} (hV : Generic_d M Q S w V) :
    ∀ q, Push_generic_d M F Q S (Pull_generic_d M F V) q ↔ V q := by
  intro q
  constructor
  · rintro ⟨hqQ, p, y, ⟨v, hpv, hvV⟩, hpy, hyq⟩
    have heq := h.embed.functional p y v hpy hpv
    subst v
    exact hV.upward y q hvV hqQ hyq
  · intro hqV
    have hq := hV.proper q hqV
    let ρ : Env M 5 := ((((⟨fun _ => P, fun _ => P⟩ : Env M 1).push z).push F).push Q).push S
    let η : Env M 6 := ρ.push q
    let ψ : UnarySchema 6 := {
      code := closedₛ .existsE (.conj (.mem .newest (.bound 7))
        (.conj (.neg (Formula.extensionalEq .newest (.bound 6)))
          (.conj (entry_m .newest (.bound 1) (.bound 5))
            (entry_m (.bound 1) (.bound 2) (.bound 3))))) }
    have hψ y : ψ.denote η y ↔ ∃ p, M.mem p P ∧ p ≠ z ∧ Entry_d M p y F ∧ Entry_d M y q S := by
      simp only [schema_eval, ψ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
        Formula.satisfies_mem_iff, Formula.satisfies_neg_iff,
        Formula.satisfies_extensionalEq_iff_eq hZF.1, entry_sat_l M hZF.1,
        Definitional.Term.eval_newest]
      rfl
    obtain_dep ⟨D, hD⟩ := ZF.separation_exists_d hZF ψ η Q
    have specD y : M.mem y D ↔ M.mem y Q ∧
        ∃ p, M.mem p P ∧ p ≠ z ∧ Entry_d M p y F ∧ Entry_d M y q S :=
      (hD y).trans (and_congr_right fun _ => hψ y)
    have denseD : Dense_d M Q S w (fun y => M.mem y D) q := by
      intro r hr
      obtain_dep ⟨p, y, hpP, hpz, hpy, hyr⟩ := h.dense r hr.1 hr.2.1
      exact ⟨y, hyr, (specD y).mpr
        ⟨hyr.1, p, hpP, hpz, hpy, L.trans y r q hyr.1 hr.1 hq.1 hyr.2.2 hr.2.2⟩⟩
    obtain_dep ⟨y, hyV, hyD⟩ := hV.meets q hqV D denseD
    obtain_dep ⟨_, p, _, _, hpy, hyq⟩ := (specD y).mp hyD
    exact_pack ⟨hq.1, p, y, ⟨y, hpy, hyV⟩, hpy, hyq⟩

/-- 稠密嵌入下，任意目标名称都可经由复合搬运等价地回拉为源名称。 -/
theorem dense_name_pull_l (_O : Cond_order_d M P R z) (L : Cond_order_d M Q S w)
    (hZF : M.Models ZF) (h : Dense_embed_d M P R z Q S w F) {t} (ht : Name_d M Q t) :
    ∃ s u, Name_d M P s ∧ Nmap_d M F s u ∧ Name_d M Q u ∧
      ∀ q, M.mem q Q → Eq_force_d M Q S w q u t := by
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  -- 直接构造带两个参数 `S` 与 `Q` 的稠密回拉关系图 K ⊆ Q × P
  let ρK' : Env M 6 := (((((⟨fun _ => Q, fun _ => Q⟩ : Env M 1).push S).push w).push P).push z).push F
  let φK' : BinarySchema 6 := {
    code := closedₛ .conj (.mem (.bound 1) (.bound 7))
      (.conj (.neg (Formula.extensionalEq (.bound 1) (.bound 5)))
        (.conj (.mem .newest (.bound 4))
          (.conj (.neg (Formula.extensionalEq .newest (.bound 3)))
            (.existsE (.conj (entry_m (.bound 1) .newest (.bound 3))
              (below_m (.bound 8) (.bound 7) (.bound 6) .newest (.bound 2))))))) }
  have hφK b p : φK'.denote ρK' b p ↔
      M.mem b Q ∧ b ≠ w ∧ M.mem p P ∧ p ≠ z ∧
      ∃ y, Entry_d M p y F ∧ Below_d M Q S w y b := by
    simp only [schema_eval, φK', Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq hZF.1,
      Formula.satisfies_exists_iff, entry_sat_l M hZF.1, below_sat_l M hZF.1,
      Definitional.Term.eval_newest]
    rfl
  obtain ⟨U₀, hU₀⟩ := KP.exists_unionOfTwo (ZF.modelsKP hZF) Q P
  obtain_dep ⟨K, _, hK'⟩ := ZF.exists_setRelationOn_of_denote hZF I φK' ρK' U₀
  have hK b p : Entry_d M b p K ↔
      M.mem b Q ∧ b ≠ w ∧ M.mem p P ∧ p ≠ z ∧
      ∃ y, Entry_d M p y F ∧ Below_d M Q S w y b := by
    refine (hK' b p).trans ?_
    rw [hφK]
    exact ⟨fun hh => hh.2.2, fun hh => ⟨(hU₀ b).mpr (Or.inl hh.1), (hU₀ p).mpr (Or.inr hh.2.2.1), hh⟩⟩
  obtain_dep ⟨s, hs⟩ := nmap_exists_l M hZF K t
  have hsN : Name_d M P s := nmap_name_l M hZF (fun b p hbp => ((hK b p).mp hbp).2.2.1) hs
  obtain_dep ⟨u, hu⟩ := nmap_exists_l M hZF F s
  have huN : Name_d M Q u := nmap_name_l M hZF (fun p y hpy => (h.embed.domain p y hpy).2.2.1) hu
  obtain_dep ⟨X, htX, huX, hX⟩ := name_support_l M (KP.exists_pair (ZF.modelsKP hZF))
    (KP.exists_union (ZF.modelsKP hZF)) ht huN
  let ρG : Env M 3 := (⟨fun _ => Q, fun _ => Q⟩ : Env M 1).push F |>.push K
  let φG : BinarySchema 4 := {
    code := closedₛ .conj (name_m (.bound 5) .newest)
      (.existsE (.conj (nmap_m (.bound 4) (.bound 1) .newest)
        (nmap_m (.bound 5) .newest (.bound 2)))) }
  obtain_dep ⟨G, hG⟩ := rel_separation_l hZF φG ρG Q X
  have specG q u' t' : Rel_d M G q u' t' ↔
      M.mem q Q ∧ M.mem u' X ∧ M.mem t' X ∧ Name_d M Q t' ∧
      ∃ s', Nmap_d M K t' s' ∧ Nmap_d M F s' u' := by
    simpa only [schema_eval, φG, Formula.satisfies_conj_iff, Formula.satisfies_exists_iff,
      name_sat_l M hZF.1, nmap_sat_l M hZF.1] using! hG q u' t'
  have hBisim : Bisim_d M Q S w G := by
    intro q u' t' hRel
    obtain_dep ⟨hqQ, hu'X, ht'X, ht'N, s', hs', hu'⟩ := (specG q u' t').mp hRel
    refine ⟨?_, ?_⟩
    · intro u₁ y₁ hu₁ r hr hrS
      obtain_dep ⟨v, p, hvs', hvu₁, hpy₁⟩ :=
        (nmap_entry_l M hZF.1 (check_ind_l M hZF) (KP.exists_pair (ZF.modelsKP hZF)) hu' u₁ y₁).mp hu₁
      obtain_dep ⟨a, b, hab, hav, hbp⟩ :=
        (nmap_entry_l M hZF.1 (check_ind_l M hZF) (KP.exists_pair (ZF.modelsKP hZF)) hs' v p).mp hvs'
      obtain_dep ⟨hbQ, _, _, _, y', hpy', hy'b⟩ := (hK b p).mp hbp
      have heq := h.embed.functional p y' y₁ hpy' hpy₁
      subst y'
      have hy₁ := h.embed.domain p y₁ hpy₁
      have hr' := L.trans r y₁ b hr.1 hy₁.2.2.1 hbQ hrS hy'b.2.2
      exact_pack ⟨r, a, b, below_refl_l L hr.1 hr.2.1, hab, hr',
        (specG r u₁ a).mpr ⟨hr.1, (supp_entry_l M hX hu'X hu₁).1, (supp_entry_l M hX ht'X hab).1,
          (name_entry_l M ht'N hab).1, v, hav, hvu₁⟩⟩
    · intro a b hab r hr hrS
      have haN := (name_entry_l M ht'N hab).1
      have hbQ := (name_entry_l M ht'N hab).2
      have hbw : b ≠ w := fun he => hr.2.1 (L.zero r hr.1 (he ▸ hrS))
      obtain_dep ⟨p, y, hpP, hpz, hpy, hyr⟩ := h.dense r hr.1 hr.2.1
      have hyb : Below_d M Q S w y b := ⟨hyr.1, hyr.2.1, L.trans y r b hyr.1 hr.1 hbQ hyr.2.2 hrS⟩
      have hbp : Entry_d M b p K := (hK b p).mpr ⟨hbQ, hbw, hpP, hpz, y, hpy, hyb⟩
      obtain_dep ⟨v, hav⟩ := nmap_exists_l M hZF K a
      have hvs' : Entry_d M v p s' :=
        (nmap_entry_l M hZF.1 (check_ind_l M hZF) (KP.exists_pair (ZF.modelsKP hZF)) hs' v p).mpr
          ⟨a, b, hab, hav, hbp⟩
      obtain ⟨u₁, hvu₁⟩ := nmap_exists_l M hZF F v
      have hu₁y : Entry_d M u₁ y u' :=
        (nmap_entry_l M hZF.1 (check_ind_l M hZF) (KP.exists_pair (ZF.modelsKP hZF)) hu' u₁ y).mpr
          ⟨v, p, hvs', hvu₁, hpy⟩
      exact_pack ⟨y, u₁, y, hyr, hu₁y, L.refl y hyr.1,
        (specG y u₁ a).mpr ⟨hyr.1, (supp_entry_l M hX hu'X hu₁y).1, (supp_entry_l M hX ht'X hab).1,
          haN, v, hav, hvu₁⟩⟩
  refine_pack ⟨s, u, hsN, hu, huN, fun q hq => ⟨hq, G, hBisim, ?_⟩⟩
  exact (specG q u t).mpr ⟨hq, huX, htX, ht, s, hs, hu⟩

/-- 任意单值关系图保持规范名称递归：若 `F(b_G) = b_V`，则 `Check b_G a t` 被搬运为 `Check b_V a u`。 -/
theorem nmap_check_l (hZF : M.Models ZF) {F bG bV a t u}
    (hf : ∀ p x y, Entry_d M p x F → Entry_d M p y F → x = y)
    (hb : Entry_d M bG bV F) (ht : Check_d M bG a t) (hu : Check_d M bV a u) :
    Nmap_d M F t u := by
  have hI : Mem_ind_d M := check_ind_l M hZF
  let hP := KP.exists_pair (ZF.modelsKP hZF)
  obtain ⟨B₀, hB₀⟩ := hP bG bG
  have hbG0 : M.mem bG B₀ := (hB₀ bG).mpr (Or.inl rfl)
  obtain ⟨B₁, hB₁⟩ := hP bV bV
  have hbV0 : M.mem bV B₁ := (hB₁ bV).mpr (Or.inl rfl)
  let ρ : Env M 3 := ((⟨fun _ => F, fun _ => F⟩ : Env M 1).push bG).push bV
  let φ : UnarySchema 3 := {
    code := closedₛ .forallE (.forallE (.imp
      (check_m (.bound 4) (.bound 2) (.bound 1))
      (.imp (check_m (.bound 3) (.bound 2) .newest)
        (nmap_m (.bound 5) (.bound 1) .newest)))) }
  have hφ x : φ.denote ρ x ↔ ∀ s v, Check_d M bG x s → Check_d M bV x v → Nmap_d M F s v := by
    simp only [schema_eval, φ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      check_sat_l M hZF.1, nmap_sat_l M hZF.1, Definitional.Term.eval_newest]
    rfl
  have hall := hI φ ρ (fun x ih => (hφ x).mpr (by
    intro s v hs hv
    obtain_dep ⟨w, hw⟩ := nmap_exists_l M hZF F s
    suffices w = v from this ▸ hw
    apply hZF.1.eq_of_same_members
    intro p
    constructor
    · intro hp
      obtain_dep ⟨c, b, c', b', hcb, hcc', hbb', hkp⟩ := (nmap_mem_l M hZF.1 hI hw p).mp hp
      obtain_dep ⟨hbbG, y, hy, hc⟩ := (check_entry_l M hZF.1 hI hP hs c b).mp hcb
      subst b
      have hb' := hf bG b' bV hbb' hb
      subst b'
      obtain_dep ⟨c₀, hc₀, _, _⟩ := zf_check_l M hZF hbV0 y
      have hnm := (hφ y).mp (ih y hy) c c₀ hc hc₀
      have heq := nmap_unique_l M hZF.1 hI F c c' c₀ hcc' hnm
      subst c'
      exact (check_mem_l M hZF.1 hI hv p).mpr ⟨y, c₀, hy, hc₀, hkp⟩
    · intro hp
      obtain_dep ⟨y, c₀, hy, hc₀, hkp⟩ := (check_mem_l M hZF.1 hI hv p).mp hp
      obtain_dep ⟨c, hc, _, _⟩ := zf_check_l M hZF hbG0 y
      have hnm := (hφ y).mp (ih y hy) c c₀ hc hc₀
      have hcb := (check_entry_l M hZF.1 hI hP hs c bG).mpr ⟨rfl, y, hy, hc⟩
      exact (nmap_mem_l M hZF.1 hI hw p).mpr ⟨c, bG, c₀, bV, hcb, hnm, hb, hkp⟩))
  exact (hφ a).mp (hall a) t u ht hu

/-- 在 `Dense_embed_d` 下，阶段扩张嵌入成为成员同构双射，且在对应基点处与地模型嵌入交换。 -/
theorem dense_extension_iso_l (O : Cond_order_d M P R z) (L : Cond_order_d M Q S w)
    (hZF : M.Models ZF) (h : Dense_embed_d M P R z Q S w F)
    {V : M.Domain → Prop} (hV : Generic_d M Q S w V) :
    let G := Pull_generic_d M F V
    let E := extension_l M hZF P R z G
    let N := extension_l M hZF Q S w V
    ∃ e : E.Domain → N.Domain,
      (∀ a s t, Qval_d M P R z G s a → Nmap_d M F s t → Qval_d M Q S w V t (e a)) ∧
      (∀ x y : E.Domain, x ∈ y ↔ e x ∈ e y) ∧
      Function.Injective e ∧ Function.Surjective e ∧
      ∀ bG bV (_hbG : Pull_generic_d M F V bG) (_hbV : V bV), Entry_d M bG bV F →
        ∀ (eG : M.Domain → E.Domain) (eV : M.Domain → N.Domain),
          (∀ a s, Check_d M bG a s → Qval_d M P R z G s (eG a)) →
          (∀ a t, Check_d M bV a t → Qval_d M Q S w V t (eV a)) →
          ∀ a, e (eG a) = eV a := by
  intro G E N
  have inh := h.embed.pull_inhabited_l O hZF hV
  have hG := reg_generic_l O L hZF h.embed hV inh
  obtain_dep ⟨e, heval, hemem, heinj⟩ := stage_extension_l O L hZF h.embed hV inh
  refine_pack ⟨e, heval, fun x y => ?_, heinj, ?_, ?_⟩
  · constructor
    · intro hxy
      exact (hemem y (e x)).mpr ⟨x, hxy, rfl⟩
    · intro hexy
      obtain_dep ⟨c, hcy, hecx⟩ := (hemem y (e x)).mp hexy
      exact heinj hecx ▸ hcy
  · intro y
    obtain_dep ⟨t, htN, ht⟩ := value_name_l y
    obtain_dep ⟨s, u, hsN, hsu, huN, hEq⟩ := dense_name_pull_l O L hZF h htN
    obtain_dep ⟨a, ha⟩ := name_value_l (R := R) (z := z) (U := G) hsN
    have hea : Qval_d M Q S w V u (e a) := heval a s u ha hsu
    obtain_dep ⟨q, hqV⟩ := hV.inhabited
    exact ⟨a, (qval_eq_l L hZF hV hea ht).mp ⟨q, hqV, hEq q (hV.proper q hqV).1⟩⟩
  · intro bG bV hbG hbV hbb eG eV hvG hvV a
    obtain_dep ⟨s, hs, _, _⟩ := zf_check_l M hZF (hG.proper bG hbG).1 a
    obtain_dep ⟨t, ht, _, _⟩ := zf_check_l M hZF (hV.proper bV hbV).1 a
    exact qval_unique_l (heval (eG a) s t (hvG a s hs)
      (nmap_check_l hZF h.embed.functional hbb hs ht)) (hvV a t ht)

end GenericTransfer

section SuborderTransfer
variable {M} {B R z ω : M.Domain}

/-- 取模型内由有限序列空间驱动的小集合族在指定载体上的交迹，装配稠密子偏序上的 properness。 -/
private theorem dense_suborder_proper_aux_l
    (hZFC : M.Models ZFC) (O : Cond_order_d M B R z) {P R₀ F ω}
    (hω : M.IsOmega ω) (hSub : M.MemberSubset P B)
    (hDense : Dense_embed_d M P R₀ P B R z F)
    (hR₀ : ∀ p q, Entry_d M p q R₀ ↔ M.mem p P ∧ M.mem q P ∧ Entry_d M p q R)
    (hF : ∀ p q, Entry_d M p q F ↔ M.mem p P ∧ q = p)
    (hPr : Proper_d (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω B R z) :
    Proper_d (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω P R₀ P := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair hKP)
  intro X hPX
  obtain_dep ⟨X_B, C_B, hBase⟩ := pr_base_exists_l I hZF hPr
  -- 将 P ∩-子集 D 映到 B 中对应的向上扩展稠密集 D*
  obtain_dep ⟨PowP, hPowP⟩ := ZF.exists_powerSet hZF P
  obtain_dep ⟨PowB, hPowB⟩ := ZF.exists_powerSet hZF B
  let ρΦ : Env M 4 := (((⟨fun _ => B, fun _ => B⟩ : Env M 1).push z).push F).push R
  let φΦ : BinarySchema 4 := {
    code := closedₛ .forallE (.iff (.mem .newest (.bound 1))
      (.conj (.mem .newest (.bound 6)) (.conj (.neg (Formula.extensionalEq .newest (.bound 5)))
        (.existsE (.existsE (.conj (.mem (.bound 1) (.bound 4))
          (.conj (entry_m (.bound 1) .newest (.bound 6))
            (entry_m (.bound 2) .newest (.bound 5))))))))) }
  have hφΦ D D' : φΦ.denote ρΦ D D' ↔
      ∀ s, M.mem s D' ↔ M.mem s B ∧ s ≠ z ∧ ∃ d y, M.mem d D ∧ Entry_d M d y F ∧ Entry_d M s y R := by
    simp only [schema_eval, φΦ, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff, Formula.satisfies_conj_iff, Formula.satisfies_neg_iff,
      Formula.satisfies_extensionalEq_iff_eq hZF.1, Formula.satisfies_exists_iff,
      entry_sat_l M hZF.1, Definitional.Term.eval_newest]
    rfl
  obtain_dep ⟨Φ, hΦFn, hΦ⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φΦ ρΦ
    (source := PowP) (target := PowB)
    (fun D _ => by
      let ψ : UnarySchema 5 := {
        code := closedₛ .conj (.neg (Formula.extensionalEq .newest (.bound 4)))
          (.existsE (.existsE (.conj (.mem (.bound 1) (.bound 3))
            (.conj (entry_m (.bound 1) .newest (.bound 5))
              (entry_m (.bound 2) .newest (.bound 4)))))) }
      obtain_dep ⟨D', hD'⟩ := ZF.separation_exists_d hZF ψ (ρΦ.push D) B
      exact ⟨D', (hφΦ D D').mpr fun s => (hD' s).trans (and_congr_right fun _ => by
        simp only [schema_read, ψ, Formula.satisfies_conj_iff, Formula.satisfies_neg_iff,
          Formula.satisfies_extensionalEq_iff_eq hZF.1, Formula.satisfies_exists_iff,
          Formula.satisfies_mem_iff, entry_sat_l M hZF.1, Definitional.Term.eval_newest]
        rfl)⟩)
    (fun D _ D₁ D₂ h₁ h₂ => hZF.1.eq_of_same_members D₁ D₂ fun s =>
      ((hφΦ D D₁).mp h₁ s).trans ((hφΦ D D₂).mp h₂ s).symm)
    (fun D D' _ hDD' => (hPowB D').mpr fun s hs => (((hφΦ D D').mp hDD' s).mp hs).1)
  -- 将全部所需参数打入种子并由正则 H(χ) 覆盖
  obtain ⟨e₀, he₀⟩ := KP.exists_empty hKP
  obtain ⟨A₁, hA₁⟩ := KP.exists_insert hKP e₀ ω
  obtain ⟨A₂, hA₂⟩ := KP.exists_insert hKP A₁ P
  obtain ⟨A₃, hA₃⟩ := KP.exists_insert hKP A₂ R₀
  obtain ⟨A₄, hA₄⟩ := KP.exists_insert hKP A₃ B
  obtain ⟨A₅, hA₅⟩ := KP.exists_insert hKP A₄ R
  obtain ⟨A₆, hA₆⟩ := KP.exists_insert hKP A₅ z
  obtain ⟨A₇, hA₇⟩ := KP.exists_insert hKP A₆ F
  obtain ⟨A₈, hA₈⟩ := KP.exists_insert hKP A₇ Φ
  obtain ⟨A₉, hA₉⟩ := KP.exists_insert hKP A₈ C_B
  obtain_dep ⟨A, hA⟩ := KP.exists_insert hKP A₉ X
  obtain_dep ⟨U, hU⟩ := KP.exists_pair hKP A X
  obtain_dep ⟨χ, H, hχ, hωχ, hH, hUH⟩ := ZFC.h_cover_l I hZFC hω U
  have hHtr := ZF.h_transitive_l I hZF hH
  have hAH : M.mem A H := hHtr U hUH A ((hU A).mpr (Or.inl rfl))
  have hXH : M.mem X H := hHtr U hUH X ((hU X).mpr (Or.inr rfl))
  have hA_sub : M.MemberSubset A H := fun x hx => hHtr A hAH x hx
  have hX_sub : M.MemberSubset X H := fun x hx => hHtr X hXH x hx
  have hAc : M.CardinalLessOrEqual I A ω := by
    have h0 := ZF.finite_countable_l I hZF hω (ZF.finite_empty_l I hZF hω he₀)
    have h1 := ZF.countable_insert_l I hZF hω h0 hA₁
    have h2 := ZF.countable_insert_l I hZF hω h1 hA₂
    have h3 := ZF.countable_insert_l I hZF hω h2 hA₃
    have h4 := ZF.countable_insert_l I hZF hω h3 hA₄
    have h5 := ZF.countable_insert_l I hZF hω h4 hA₅
    have h6 := ZF.countable_insert_l I hZF hω h5 hA₆
    have h7 := ZF.countable_insert_l I hZF hω h6 hA₇
    have h8 := ZF.countable_insert_l I hZF hω h7 hA₈
    have h9 := ZF.countable_insert_l I hZF hω h8 hA₉
    exact ZF.countable_insert_l I hZF hω h9 hA
  have hA_mem (x : M.Domain) : M.mem x A ↔
      x = ω ∨ x = P ∨ x = R₀ ∨ x = B ∨ x = R ∨ x = z ∨ x = F ∨ x = Φ ∨ x = C_B ∨ x = X := by
    simp only [hA, hA₉, hA₈, hA₇, hA₆, hA₅, hA₄, hA₃, hA₂, hA₁, iff_false_intro (he₀ x), false_or, or_assoc]
  have hωH : M.mem ω H := hA_sub ω ((hA_mem ω).mpr (Or.inl rfl))
  obtain_dep ⟨c, T, hModel, hMem⟩ := smdl_membership_l I hZF ⟨ω, hωH⟩
  obtain_dep ⟨u, C_sk, S_sk, T_sk, D_sk, K_sk, hSsk⟩ := ssk_exists_l I hZFC hω c hModel.2.1
  obtain_dep ⟨id, hid⟩ := ZF.exists_identityBijection hZF I ω
  have ht := ZF.countable_product_l I hZF hω (scode_countable_l I hZF hω hSsk.codes) ⟨id, hid.1⟩ hSsk.labels
  obtain_dep ⟨C, hC, hTrace⟩ := ZFC.fc_trace_club_l I hZFC hω hSsk.params hSsk.domain
    hSsk.graph ht hA_sub hAc hX_sub
  refine ⟨C, hC, fun Y hY p hpY hpP hpz => ?_⟩
  obtain_dep ⟨N, hn, hNc, heq⟩ := (hTrace Y).mp hY
  have hAN : M.MemberSubset A N := fun x hx => hn.1 x hx
  have hωN : M.mem ω N := hAN ω ((hA_mem ω).mpr (Or.inl rfl))
  have hPN : M.mem P N := hAN P ((hA_mem P).mpr (Or.inr (Or.inl rfl)))
  have hBN : M.mem B N := hAN B ((hA_mem B).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hRN : M.mem R N := hAN R ((hA_mem R).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  have hFN : M.mem F N := hAN F ((hA_mem F).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  have hΦN : M.mem Φ N := hAN Φ ((hA_mem Φ).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
  have hCN : M.mem C_B N := hAN C_B ((hA_mem C_B).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
  obtain_dep ⟨d, S', hSubN, hElem⟩ := selem_of_skolem_l I hZF hω hModel hSsk.codes hn.2.2.1
    (hSsk.point_mem_l I hZF hω hModel hn.2.2.2.1) (hSsk.closed_l I hn.2.2.1 hn.2.2.2.1)
  have hpB := hSub p hpP
  -- 整理不等条件，确保直接消费 pr_base_master_l
  have hpz' : p ≠ z := (hDense.embed.domain p p ((hF p p).mpr ⟨hpP, rfl⟩)).2.2.2
  have hpN : M.mem p N := ((heq p).mp hpY).1
  obtain_dep ⟨q, hqp, hqm⟩ := pr_base_master_l hZFC hω hχ hωχ hH ⟨hModel, hMem⟩ hSubN hElem
    hωN hCN hNc hBase hpN hpB hpz'
  obtain_dep ⟨r, y, hrP, _, hry, hyq⟩ := hDense.dense q hqm.1 hqm.2.1
  have hyF : y = r := ((hF r y).mp hry).2
  subst y
  have hrpB : Entry_d M r p R := O.trans r q p (hSub r hrP) hqm.1 hpB hyq.2.2 hqp.2.2
  have hrr₀ : r ≠ P := fun he => KP.mem_irrefl_d hKP P (he ▸ hrP)
  refine ⟨r, ⟨hrP, hrr₀, (hR₀ r p).mpr ⟨hrP, hpP, hrpB⟩⟩, hrP, hrr₀, fun D hDY hDen u hu => ?_⟩
  have hDN : M.mem D N := ((heq D).mp hDY).1
  have hDPow : M.mem D PowP := (hPowP D).mpr fun a ha => (hDen.1 a ha).1
  obtain_dep ⟨D', _, hΦD'⟩ := hΦFn.2.2 D hDPow
  have hD'N : M.mem D' N := selem_entry_value_l I hMem hHtr hZF hω hSubN hElem hΦN hDN
    (fun a b c => hΦFn.1.2 a b c) hΦD'
  have hD'spec s : M.mem s D' ↔ M.mem s B ∧ s ≠ z ∧
      ∃ d y, M.mem d D ∧ Entry_d M d y F ∧ Entry_d M s y R :=
    (hφΦ D D').mp ((hΦ D D').mp hΦD').2 s
  have hDen' : Dense_set_d M B R z D' := by
    refine ⟨fun s hs => ⟨((hD'spec s).mp hs).1, ((hD'spec s).mp hs).2.1⟩, fun a haB haz => ?_⟩
    obtain_dep ⟨a₀, v, ha₀P, ha₀z, ha₀v, hva⟩ := hDense.dense a haB haz
    have hv : v = a₀ := ((hF a₀ v).mp ha₀v).2
    subst v
    have ha₀nz : a₀ ≠ P := fun he => KP.mem_irrefl_d hKP P (he ▸ ha₀P)
    obtain_dep ⟨d, hd, hdD⟩ := hDen.2 a₀ ha₀P ha₀nz
    have hdB := hSub d hd.1
    have hdz : d ≠ z := (hDense.embed.domain d d ((hF d d).mpr ⟨hd.1, rfl⟩)).2.2.2
    have hdR : Entry_d M d a₀ R := ((hR₀ d a₀).mp hd.2.2).2.2
    refine ⟨d, ⟨hdB, hdz, O.trans d a₀ a hdB hva.1 haB hdR hva.2.2⟩,
      (hD'spec d).mpr ⟨hdB, hdz, d, d, hdD, (hF d d).mpr ⟨hd.1, rfl⟩, O.refl d hdB⟩⟩
  have huB : Below_d M B R z u q := by
    have huP := hu.1
    have hur : Entry_d M u r R := ((hR₀ u r).mp hu.2.2).2.2
    have huz : u ≠ z := (hDense.embed.domain u u ((hF u u).mpr ⟨huP, rfl⟩)).2.2.2
    exact ⟨hSub u huP, huz, O.trans u r q (hSub u huP) (hSub r hrP) hqm.1 hur hyq.2.2⟩
  obtain_dep ⟨s, hsD', hsN, v, hvu, hvs⟩ := hqm.2.2 D' hD'N hDen' u huB
  let hMSrcExt := smem_ext_l I hSubN.source hMem hHtr hZF.1
  let ρW : Env (smdl_structure_l I (R := T) hSubN.source.2.1) 4 :=
    (((⟨fun _ => ⟨F, hSubN.subset F hFN⟩, fun _ => ⟨F, hSubN.subset F hFN⟩⟩ :
      Env (smdl_structure_l I (R := T) hSubN.source.2.1) 1).push
      ⟨R, hSubN.subset R hRN⟩).push ⟨D, hSubN.subset D hDN⟩).push ⟨s, hSubN.subset s hsN⟩
  let ηW : Env (smdl_structure_l I (R := S') hSubN.target.2.1) 4 :=
    (((⟨fun _ => ⟨F, hFN⟩, fun _ => ⟨F, hFN⟩⟩ :
      Env (smdl_structure_l I (R := S') hSubN.target.2.1) 1).push
      ⟨R, hRN⟩).push ⟨D, hDN⟩).push ⟨s, hsN⟩
  let φW : BinarySchema 4 := {
    code := closedₛ .conj (.mem (.bound 1) (.bound 3))
      (.conj (entry_m (.bound 1) .newest (.bound 5)) (entry_m (.bound 2) .newest (.bound 4))) }
  have hφW (d' y' : (smdl_structure_l I (R := T) hSubN.source.2.1).Domain) : φW.denote ρW d' y' ↔
      M.mem d'.val D ∧ Entry_d M d'.val y'.val F ∧ Entry_d M s y'.val R := by
    simp only [schema_eval, φW, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      entry_sat_l _ hMSrcExt]
    exact and_congr (smem_member_l I hSubN.source hMem d' ⟨D, hSubN.subset D hDN⟩)
      (and_congr (smem_entry_l I hSubN.source hMem hHtr d' y' ⟨F, hSubN.subset F hFN⟩)
        (smem_entry_l I hSubN.source hMem hHtr ⟨s, hSubN.subset s hsN⟩ y' ⟨R, hSubN.subset R hRN⟩))
  obtain_dep ⟨_, _, d₀, y₀, hd₀D, hd₀y, hsy⟩ := (hD'spec s).mp hsD'
  have hd₀H : M.mem d₀ H := hHtr D (hSubN.subset D hDN) d₀ hd₀D
  have hy₀H : M.mem y₀ H := hHtr B (hSubN.subset B hBN) y₀ (hDense.embed.domain d₀ y₀ hd₀y).2.2.1
  obtain_dep ⟨d', y', hd'y'⟩ := selem_binary_witness_l I hZF hω hSubN hElem φW ρW ηW
    (fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl)
    ⟨⟨d₀, hd₀H⟩, ⟨y₀, hy₀H⟩, (hφW ⟨d₀, hd₀H⟩ ⟨y₀, hy₀H⟩).mpr ⟨hd₀D, hd₀y, hsy⟩⟩
  obtain_dep ⟨hd'D, hd'yF, hsyR⟩ := (hφW ⟨d'.val, hSubN.subset d'.val d'.property⟩
    ⟨y'.val, hSubN.subset y'.val y'.property⟩).mp hd'y'
  have heqy' : y'.val = d'.val := ((hF d'.val y'.val).mp hd'yF).2
  have hd'P := (hDen.1 d'.val hd'D).1
  have hd'Y : M.mem d'.val Y := (heq d'.val).mpr ⟨d'.property, hPX d'.val hd'P⟩
  obtain_dep ⟨t, y₁, htP, htP', hty₁, hy₁v⟩ := hDense.dense v hvu.1 hvu.2.1
  have hy₁t : y₁ = t := ((hF t y₁).mp hty₁).2
  subst y₁
  have htB := hSub t htP
  have htdB : Entry_d M t d'.val R := by
    have htv := hy₁v.2.2
    have hts : Entry_d M t s R := O.trans t v s htB hvu.1 ((hD'spec s).mp hsD').1 htv hvs
    exact O.trans t s d'.val htB ((hD'spec s).mp hsD').1 (hSub d'.val hd'P) hts (heqy' ▸ hsyR)
  have htuB : Entry_d M t u R := O.trans t v u htB hvu.1 (hSub u hu.1) hy₁v.2.2 hvu.2.2
  exact_pack ⟨d'.val, hd'D, hd'Y, t, ⟨htP, htP', (hR₀ t u).mpr ⟨htP, hu.1, htuB⟩⟩,
    (hR₀ t d'.val).mpr ⟨htP, hd'P, htdB⟩⟩

/-- 稠密子集继承原偏序与 `Ccc_d`；若在 ZFC 中且原偏序 `Proper_d`，亦继承 `Proper_d`。 -/
theorem dense_suborder_l (hZF : M.Models ZF) (O : Cond_order_d M B R z) {P : M.Domain}
    (hSub : M.MemberSubset P B) (hzP : ¬ M.mem z P)
    (hDense : ∀ q, M.mem q B → q ≠ z → ∃ p, M.mem p P ∧ Below_d M B R z p q) :
    ∃ R₀ F, (∀ v, M.mem v R₀ → ∃ p q, KPair_d M v p q) ∧
      (∀ p q, Entry_d M p q R₀ ↔ M.mem p P ∧ M.mem q P ∧ Entry_d M p q R) ∧
      (∀ p q, Entry_d M p q F ↔ M.mem p P ∧ q = p) ∧
      Cond_order_d M P R₀ P ∧ Dense_embed_d M P R₀ P B R z F ∧
      (∀ {𝒞 : OrderedPairConvention} (I' : 𝒞.Interpretation M) μ,
        Ccc_d M I' μ B R z → Ccc_d M I' μ P R₀ P) := by
  have hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  let ρR : Env M 1 := ⟨fun _ => R, fun _ => R⟩
  let φR : BinarySchema 1 := { code := closedₛ entry_m (.bound 1) .newest (.bound 2) }
  obtain_dep ⟨R₀, hGraph, hR₀'⟩ := ZF.exists_setRelationOn_of_denote hZF I φR ρR P
  have hR₀ p q : Entry_d M p q R₀ ↔ M.mem p P ∧ M.mem q P ∧ Entry_d M p q R := by
    refine (hR₀' p q).trans ?_
    simp only [schema_eval, φR, entry_sat_l M hZF.1]
    rfl
  let O₀ : Cond_order_d M P R₀ P := ⟨fun p hp => (hR₀ p p).mpr ⟨hp, hp, O.refl (hSub p hp |> fun _ => p) (hSub p hp)⟩,
    fun p q r hp hq hr hpq hqr => (hR₀ p r).mpr ⟨hp, hr, O.trans p q r (hSub p hp) (hSub q hq) (hSub r hr)
      ((hR₀ p q).mp hpq).2.2 ((hR₀ q r).mp hqr).2.2⟩,
    fun p hp hpp => False.elim (KP.mem_irrefl_d hKP P ((hR₀ p P).mp hpp).2.1)⟩
  let ρF : Env M 0 := ⟨Fin.elim0, fun _ => P⟩
  let φF : BinarySchema 0 := { code := closedₛ Formula.extensionalEq .newest (.bound 1) }
  obtain_dep ⟨F, hGraphF, hF'⟩ := ZF.exists_setRelationOn_of_denote hZF I φF ρF P
  have hF p q : Entry_d M p q F ↔ M.mem p P ∧ q = p := by
    refine (hF' p q).trans ?_
    have heq : φF.denote ρF p q ↔ q = p := readₛ Formula.satisfies_extensionalEq_iff_eq hZF.1 _ _ _
    rw [heq]
    exact ⟨fun ⟨hp, _, rfl⟩ => ⟨hp, rfl⟩, fun ⟨hp, rfl⟩ => ⟨hp, hp, rfl⟩⟩
  have hnz {p} (hp : M.mem p P) : p ≠ z := fun he => hzP (he ▸ hp)
  have hpz {p} (hp : M.mem p P) : p ≠ P := fun he => KP.mem_irrefl_d hKP P (he ▸ hp)
  have hEmbed : Dense_embed_d M P R₀ P B R z F := by
    refine ⟨{
      graph := hGraphF.1
      total := fun p hp _ => ⟨p, (hF p p).mpr ⟨hp, rfl⟩⟩
      domain := fun p x hx => let ⟨hp, he⟩ := (hF p x).mp hx; ⟨hp, hpz hp, he ▸ hSub p hp, he ▸ hnz hp⟩
      functional := fun p x y hx hy => ((hF p x).mp hx).2.trans ((hF p y).mp hy).2.symm
      injective := fun p q x hp hq => ((hF p x).mp hp).2.symm.trans ((hF q x).mp hq).2
      order := fun p q x y hp hq => by
        obtain_dep ⟨hpP, hxp⟩ := (hF p x).mp hp
        obtain_dep ⟨hqP, hyq⟩ := (hF q y).mp hq
        subst x; subst y
        exact ⟨fun hB => (hR₀ p q).mpr ⟨hpP, hqP, hB⟩, fun h0 => ((hR₀ p q).mp h0).2.2⟩
      compat := fun p q x y hp hq => by
        obtain_dep ⟨hpP, hxp⟩ := (hF p x).mp hp
        obtain_dep ⟨hqP, hyq⟩ := (hF q y).mp hq
        subst x; subst y
        constructor
        · rintro ⟨r, hr, hry⟩
          obtain_dep ⟨t, htP, htr⟩ := hDense r hr.1 hr.2.1
          exact ⟨t, ⟨htP, hpz htP, (hR₀ t p).mpr ⟨htP, hpP, O.trans t r p (hSub t htP) hr.1 (hSub p hpP) htr.2.2 hr.2.2⟩⟩,
            (hR₀ t q).mpr ⟨htP, hqP, O.trans t r q (hSub t htP) hr.1 (hSub q hqP) htr.2.2 hry⟩⟩
        · rintro ⟨t, ht, htq⟩
          have htB := hSub t ht.1
          exact ⟨t, ⟨htB, hnz ht.1, ((hR₀ t p).mp ht.2.2).2.2⟩, ((hR₀ t q).mp htq).2.2⟩
      reduction := fun q hq hqz => by
        obtain_dep ⟨p, hpP, hpq⟩ := hDense q hq hqz
        refine ⟨p, hpP, hpz hpP, fun r y hry hrp => ?_⟩
        obtain_dep ⟨hrP, hyr⟩ := (hF r y).mp hry
        subst y
        have hrB := hSub r hrP
        exact ⟨r, ⟨hrB, hnz hrP, O.trans r p q hrB (hSub p hpP) hq ((hR₀ r p).mp hrp).2.2 hpq.2.2⟩,
          O.refl r hrB⟩ }, fun q hq hqz => by
      obtain_dep ⟨p, hpP, hpq⟩ := hDense q hq hqz
      exact ⟨p, p, hpP, hpz hpP, (hF p p).mpr ⟨hpP, rfl⟩, hpq⟩⟩
  refine_pack ⟨R₀, F, hGraph.1, hR₀, hF, O₀, hEmbed, fun {𝒞} I' μ hc A hA => ?_⟩
  apply hc A
  refine ⟨fun p hp => ⟨hSub p (hA.1 p hp).1, hnz (hA.1 p hp).1⟩, fun p q hp hq hcmp => ?_⟩
  have hpp : Entry_d M p p F := (hF p p).mpr ⟨(hA.1 p hp).1, rfl⟩
  have hqq : Entry_d M q q F := (hF q q).mpr ⟨(hA.1 q hq).1, rfl⟩
  exact hA.2 p q hp hq ((hEmbed.embed.compat p q p q hpp hqq).mp hcmp)

/-- 稠密子偏序在 ZFC 下继承原偏序的 `Proper_d` 性。 -/
theorem dense_suborder_proper_l (hZFC : M.Models ZFC) (O : Cond_order_d M B R z) {P R₀ F ω}
    (hω : M.IsOmega ω) (hSub : M.MemberSubset P B)
    (hDense : Dense_embed_d M P R₀ P B R z F)
    (hR₀ : ∀ p q, Entry_d M p q R₀ ↔ M.mem p P ∧ M.mem q P ∧ Entry_d M p q R)
    (hF : ∀ p q, Entry_d M p q F ↔ M.mem p P ∧ q = p)
    (hPr : Proper_d (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω B R z) :
    Proper_d (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω P R₀ P :=
  dense_suborder_proper_aux_l hZFC O hω hSub hDense hR₀ hF hPr

/-- 任意稠密嵌入沿其像回拉内部链条件 `Ccc_d`。 -/
theorem dense_ccc_pull_l (hZF : M.Models ZF) {P R z Q S w F μ}
    (h : Reg_embed_d M P R z Q S w F)
    (hc : Ccc_d M (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) μ Q S w) :
    Ccc_d M (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) μ P R z := by
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  intro A hA
  let ρ : Env M 1 := ⟨fun _ => F, fun _ => F⟩
  let φ : BinarySchema 1 := { code := closedₛ entry_m (.bound 1) .newest (.bound 2) }
  have hφ p y : φ.denote ρ p y ↔ Entry_d M p y F := readₛ entry_sat_l M hZF.1 _ _ _ _
  obtain_dep ⟨D, hD⟩ := ZF.exists_functionalImage hZF φ ρ A
    (fun p hp => let ⟨y, hy⟩ := h.total p (hA.1 p hp).1 (hA.1 p hp).2; ⟨y, (hφ p y).mpr hy⟩)
    (fun p y₁ y₂ h₁ h₂ => h.functional p y₁ y₂ ((hφ p y₁).mp h₁) ((hφ p y₂).mp h₂))
  obtain_dep ⟨G, hGFn, hG⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ
    (fun p hp => let ⟨y, hy⟩ := h.total p (hA.1 p hp).1 (hA.1 p hp).2; ⟨y, (hφ p y).mpr hy⟩)
    (fun p _ y₁ y₂ h₁ h₂ => h.functional p y₁ y₂ ((hφ p y₁).mp h₁) ((hφ p y₂).mp h₂))
    (fun p y hp hy => (hD y).mpr ⟨p, hp, hy⟩)
  have hInj : M.IsSetInjectionFromTo I G A D := by
    refine ⟨hGFn, fun p₁ p₂ y h₁ h₂ => ?_⟩
    exact h.injective p₁ p₂ y ((hφ p₁ y).mp ((hG p₁ y).mp h₁).2) ((hφ p₂ y).mp ((hG p₂ y).mp h₂).2)
  have hDA : Antichain_d M Q S w D := by
    refine ⟨?_, ?_⟩
    · intro y hy
      obtain_dep ⟨p, _, hp⟩ := (hD y).mp hy
      exact (h.domain p y ((hφ p y).mp hp)).2.2
    · intro y₁ y₂ hy₁ hy₂ hcmp
      obtain_dep ⟨p₁, hp₁, hpy₁⟩ := (hD y₁).mp hy₁
      obtain_dep ⟨p₂, hp₂, hpy₂⟩ := (hD y₂).mp hy₂
      have hp := hA.2 p₁ p₂ hp₁ hp₂ ((h.compat p₁ p₂ y₁ y₂ ((hφ p₁ y₁).mp hpy₁) ((hφ p₂ y₂).mp hpy₂)).mp hcmp)
      subst p₂
      exact h.functional p₁ y₁ y₂ ((hφ p₁ y₁).mp hpy₁) ((hφ p₁ y₂).mp hpy₂)
  obtain_dep ⟨H, hH⟩ := hc D hDA
  exact ZF.exists_compositionInjection hZF I hInj hH

end SuborderTransfer

end YesMetaZFC.SetTheory.Pmax.Prep
