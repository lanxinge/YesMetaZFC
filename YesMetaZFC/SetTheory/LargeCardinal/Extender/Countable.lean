import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Step
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
import YesMetaZFC.SetTheory.Card.OrdinalImage
import YesMetaZFC.Tactic.DSL.SetTheory

/-! # 可数源与可数支撑的实际超幂可数

各分量投影由原测度图唯一决定，先用替代收集投影，再把极限写成
有限支撑与源内代表的可数集合的像。只用 ZF，不选取各商类的代表。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

private set_predicate Ec_project_d / ec_project_m (ω κ L X R F Z a p) in M using hZF, hZF.1, I :=
  ⟪∃ c n D U G C V, esp_entry(a, c, Z) ∧ n ∈ ω ∧ Fn0_d(n, L, a) ∧
    Ep_space_d(κ, n, D) ∧ esp_entry(a, U, F) ∧
    (∀ f, f ∈ G ↔ f ∈ X ∧ Fn0_d(D, X, f)) ∧
    ep_component_model(D, X, U, R, c, G, p, C, V)⟫

private theoremₛ ec_project_unique_l {ω κ L X R F Z a p q} (ff : M.IsSetFunction I F)
    (hp : Ec_project_d hZF ω κ L X R F Z a p) (hq : Ec_project_d hZF ω κ L X R F Z a q) : p = q := by
  obtain_dep ⟨c, n, D, U, G, C, V, _, _, ha, hd, hu, hg, mp⟩ := hp
  obtain_dep ⟨c', n', D', U', G', C', V', _, _, ha', hd', hu', hg', mq⟩ := hq
  have en := ha'.domain_eq_l hZF.1 ha
  subst n'
  have ed := hZF.1.eq_of_same_members D' D (fun x => (hd' x).trans (hd x).symm)
  subst D'
  have eu := ff.2 a U' U hu' hu
  subst U'
  have eg := hZF.1.eq_of_same_members G' G (fun f => (hg' f).trans (hg f).symm)
  subst G'
  exact mp.map.projection.1.1.eq_of_pairMember_iff hZF.1 mq.map.projection.1.1
    (fun f B => (mp.map.classes f B).trans (mq.map.classes f B).symm)

private set_predicate Ec_count_image_d / ec_count_image_m (P q v E) in M :=
  ⟪∃ a f r B u, kpair_sat_l(v,a,f) ∧ esp_entry(a,r,P) ∧
    esp_entry(f,B,r) ∧ kpair_sat_l(u,a,B) ∧ esp_entry(u,E,q)⟫

theoremₛ ep_countable_l {ω κ L X R F J O Z A p T S q C W}
    (hω : M.IsOmega ω) (ff) (cx : M.CardinalLessOrEqual I X ω) (cl : M.CardinalLessOrEqual I L ω)
    (h : Ep_system_d I ω κ L X R F J O Z A p T S) (limit : Di_limit_d A p T S q C W) :
    M.CardinalLessOrEqual I C ω := by
  have small {B D} (sub : M.MemberSubset B D) (hd : M.CardinalLessOrEqual I D ω) : M.CardinalLessOrEqual I B ω := by
    obtainₛ f, hf := ⟪B ↪ D⟫ using I via sub
    obtain_dep ⟨g, hg⟩ := hd
    balance [ZF.exists_compositionInjection]
  obtain_dep ⟨V, hv, cv⟩ := ZF.fseq_countable_space_l I hZF hω cl
  have cj : M.CardinalLessOrEqual I J ω := small (fun a ha => by
    obtain_dep ⟨n, hn, hf, _⟩ := (h.indices a).mp ha
    exact (hv a).mpr ⟨n, hn, by balance [fn0_function_l]⟩) cv
  obtainₛ H, hh := ⟪J × X⟫ using I
  have ch := ZF.countable_product_l I hZF hω cj cx hh
  obtain_dep ⟨D, hz⟩ := h.codes
  have models := h.components
  obtainₛ V, vs, P, pf, ps := ⟪a ∈ J ↦ r | Ec_project_d(ω, κ, L, X, R, F, Z, a, r)⟫ using I
  case total =>
    intro a ha
    obtain_dep ⟨c, _, hc⟩ := hz.2.1 a ha
    obtain_dep ⟨n, D, U, G, r, C, V, hn, ha, hd, hu, hg, mp⟩ := models a c hc
    exact ⟨r, ⟨c, n, D, U, G, C, V, hc, hn, ha, hd, hu, hg, mp⟩⟩
  case unique => exact fun a _ r s hr hs => ec_project_unique_l hZF ff hr hs
  have proj a r (hr : Rd_entry_d a r P) := ((ps a r).mp hr).2
  obtainₛ B, legal := ⟪v ∈ H |
    ∃ E, ∃ a f r B u, KPair_d(v, a, f) ∧ Rd_entry_d(a, r, P) ∧ Rd_entry_d(f, B, r) ∧ KPair_d(u, a, B) ∧ Rd_entry_d(u, E, q)⟫
  obtainₛ f, fs, spec := ⟪v ∈ B ↦ E ∈ C |
    ∃ a f r B u, KPair_d(v, a, f) ∧ Rd_entry_d(a, r, P) ∧ Rd_entry_d(f, B, r) ∧ KPair_d(u, a, B) ∧ Rd_entry_d(u, E, q)⟫ using I
  case unique =>
    intro v _ E D he hd
    obtain_dep ⟨a, f, r, B, u, hv, hr, hfr, hu, he⟩ := he
    obtain_dep ⟨a', f', r', B', u', hv', hr', hfr', hu', hd⟩ := hd
    obtain_dep ⟨ea, ef⟩ := kpair_injective_l M hv' hv
    subst a' f'
    have er := pf.1.2 a r' r hr' hr
    subst r'
    obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, mp⟩ := proj a r hr
    have eb := mp.map.projection.1.2 f B' B hfr' hfr
    subst B'
    exact (fn0_function_l (ZF.modelsKP hZF) limit.projection).1.2 u E D he (kpair_unique_l M hZF.1 hu' hu ▸ hd)
  case bound =>
    exact fun v E _ he => he.elim fun _ ha => ha.elim fun _ hf => hf.elim fun _ hr =>
      hr.elim fun _ hb => hb.elim fun _ hu => (limit.projection.bound_l hu.2.2.2.2).2
  have onto E (he : M.mem E C) : ∃ v, M.mem v B ∧ Rd_entry_d v E f := by
    obtain_dep ⟨u, hu⟩ := (limit.range E).mp he
    obtain_dep ⟨a, D, hp, atD⟩ := (h.nodes u).mp (limit.projection.bound_l hu).1
    have ha := (h.projection.bound_l ((h.index u a D hp).mpr (limit.projection.bound_l hu).1)).2
    obtain_dep ⟨r, _, har⟩ := pf.2.2 a ha
    obtain_dep ⟨c, n, K, U, G, D', V, hac, _, _, _, _, hg, mp⟩ := proj a r har
    have hd := (ep_at_read_l hz hac mp.code.1).mp atD
    obtain_dep ⟨g, hgr⟩ := (mp.map.range D).mp hd
    have hgX := ((hg g).mp (mp.map.projection.input_mem_of_pairMember hgr)).1
    obtain_dep ⟨v, hv⟩ := (I).total a g
    have vv : ∃ a f r B u, KPair_d M v a f ∧ Rd_entry_d a r P ∧ Rd_entry_d f B r ∧ KPair_d M u a B ∧ Rd_entry_d u E q := ⟨a, g, r, D, u, hv, har, hgr, hp, hu⟩
    have vb := (legal v).mpr ⟨(hh v).mpr ⟨a, ha, g, hgX, hv⟩, E, vv⟩
    exact ⟨v, vb, (spec v E).mpr ⟨vb, vv⟩⟩
  exact ZF.ordinal_image_bound_l I hZF (hω.isOrdinal (ZF.modelsKP hZF)) (small (fun v hv => ((legal v).mp hv).1) ch) fs onto

theoremₛ It_ultra_d.countable_l {ω κ L F c d j X R Y S} (hω ff cx cl)
    (mx : Smdl_d I c X R) (my : Smdl_d I d Y S) (edge : It_ultra_d (kp_pair_l (ZF.modelsKP hZF)) ω κ L F c d j) : M.CardinalLessOrEqual I Y ω := by
  obtain_dep ⟨X', R', Y', S', J, O, Z, A, p, T, V, q, b, C, W, _, e,
    mx', my', sys, limit, _, _, bij, _⟩ := edge
  obtain_dep ⟨ex, er⟩ := smdl_unique_l I mx'.1 mx
  obtain_dep ⟨ey, es⟩ := smdl_unique_l I my'.1 my
  subst X' R' Y' S'
  balance [ZF.ordinal_image_bound_l, hω.isOrdinal, ZF.modelsKP, ep_countable_l, bij.1.1, bij.2]

end YesMetaZFC.SetTheory.LargeCardinal
