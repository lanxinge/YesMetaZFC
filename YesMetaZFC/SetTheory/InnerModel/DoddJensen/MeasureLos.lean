import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureStep
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.PointwiseSyntax

/-! # 单测度超幂的有界 Łoś 定理

真值大集由相对超滤读取。有界存在式使用原层内的最小见证函数，
所以新代表仍属于实际函数族。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal FilterZF
universe u
variable {M : Structure.{u}}

def Dj_large_d (U : M.Domain) (p : M.Domain → Prop) : Prop :=
  ∃ B, M.mem B U ∧ ∀ i, M.mem i B → p i

def Dj_holds_d {n : Nat} (U : M.Domain) (f : Fin n → M.Domain) (φ : Formula 1 n) : Prop :=
  Dj_large_d U (Dj_point_d f φ)

theorem dj_large_congr_l {D U : M.Domain} (h : Base_d D U) {p q : M.Domain → Prop}
    (e : ∀ i, M.mem i D → (p i ↔ q i)) : Dj_large_d U p ↔ Dj_large_d U q :=
  exists_congr fun B => and_congr_right fun hB => forall_congr' fun i =>
    imp_congr_right fun hi => e i (h.bounds B hB i hi)

theorem dj_large_and_l {D U : M.Domain} (h : Base_d D U) (p q : M.Domain → Prop) :
    Dj_large_d U (fun i => p i ∧ q i) ↔ Dj_large_d U p ∧ Dj_large_d U q := by
  refine ⟨fun ⟨B, hB, h⟩ => ⟨⟨B, hB, fun i hi => (h i hi).1⟩, ⟨B, hB, fun i hi => (h i hi).2⟩⟩, ?_⟩
  rintro ⟨⟨B, hB, hb⟩, ⟨C, hC, hc⟩⟩
  obtain_dep ⟨E, hE, eB, eC⟩ := h.meet B C hB hC
  exact ⟨E, hE, fun i hi => ⟨hb i (eB i hi), hc i (eC i hi)⟩⟩

theorem dj_large_trace_l {X D U B : M.Domain} (h : Sf_ultra_d X D U) {p : M.Domain → Prop}
    (hB : M.mem B X) (spec : ∀ i, M.mem i B ↔ M.mem i D ∧ p i) : M.mem B U ↔ Dj_large_d U p := by
  refine ⟨fun hb => ⟨B, hb, fun i hi => ((spec i).mp hi).2⟩, ?_⟩
  rintro ⟨C, hC, hc⟩
  exact h.upward C B hC hB (fun i hi => ((spec i).mp hi).1)
    (fun i hi => (spec i).mpr ⟨h.base.bounds C hC i hi, hc i hi⟩)

theorem dj_large_not_l (k : M.Models KP) {X D U B : M.Domain} (h : Sf_ultra_d X D U)
    (cl : Rd_closed_d X) (hD : M.mem D X) {p : M.Domain → Prop}
    (hB : M.mem B X) (spec : ∀ i, M.mem i B ↔ M.mem i D ∧ p i) :
    Dj_large_d U (fun i => ¬ p i) ↔ ¬ Dj_large_d U p := by
  refine ⟨fun hn hp => ?_, fun hn => ?_⟩
  · obtain_dep ⟨C, hC, hc⟩ := (dj_large_and_l h.base p (fun i => ¬ p i)).mpr ⟨hp, hn⟩
    obtain_dep ⟨i, hi⟩ := h.proper C hC
    exact (hc i hi).2 (hc i hi).1
  · obtain_dep ⟨C, hC, hc⟩ := cl.exists_l k .diff hD hB hD
    rcases h.decides B C hB (fun i hi => ((spec i).mp hi).1) hC hc with hp | hn'
    · exact (hn ((dj_large_trace_l h hB spec).mp hp)).elim
    · refine ⟨C, hn', fun i hi hp => ((hc i).mp hi).2 ?_⟩
      exact (spec i).mpr ⟨((hc i).mp hi).1, hp⟩

theorem dj_point_env_l {D X : M.Domain} {n} {f : Fin n → M.Domain}
    (fn : ∀ j, Fn0_d D X (f j)) {i : M.Domain} (hi : M.mem i D) (e : Fin n → M.Domain)
    (he : ∀ j, Rd_entry_d i (e j) (f j)) (φ : Formula 1 n) :
    Dj_point_d f φ i ↔ Formula.satisfies (⟨e, fun _ => i⟩ : Env M n) φ := by
  refine ⟨?_, fun h => ⟨e, he, h⟩⟩
  rintro ⟨v, hv, h⟩
  have eq : v = e := funext fun j => (fn j).2.2 i hi (v j) ((fn j).bound_l (hv j)).2
    (e j) ((fn j).bound_l (he j)).2 (hv j) (he j)
  exact eq ▸ h

theorem dj_point_coords_l {D X : M.Domain} {n} {f : Fin n → M.Domain}
    (fn : ∀ j, Fn0_d D X (f j)) {i : M.Domain} (hi : M.mem i D) :
    ∃ e : Fin n → M.Domain, ∀ j, Rd_entry_d i (e j) (f j) := by
  exact ⟨fun j => Classical.choose ((fn j).2.1 i hi),
    fun j => (Classical.choose_spec ((fn j).2.1 i hi)).2⟩

theorem dj_holds_congr_l {U : M.Domain} {n} {f : Fin n → M.Domain} {φ ψ : Formula 1 n}
    (e : ∀ ρ : Env M n, Formula.satisfies ρ φ ↔ Formula.satisfies ρ ψ) :
    Dj_holds_d U f φ ↔ Dj_holds_d U f ψ :=
  exists_congr fun _ => and_congr_right fun _ => forall_congr' fun _ => imp_congr_right fun _ =>
    exists_congr fun _ => and_congr_right fun _ => e _

theorem dj_holds_and_l {D X U : M.Domain} (h : Base_d D U) {n} {f : Fin n → M.Domain}
    (fn : ∀ j, Fn0_d D X (f j)) (φ ψ : Formula 1 n) :
    Dj_holds_d U f (.conj φ ψ) ↔ Dj_holds_d U f φ ∧ Dj_holds_d U f ψ := by
  refine (dj_large_congr_l h (fun i hi => ?_)).trans (dj_large_and_l h _ _)
  obtain_dep ⟨e, he⟩ := dj_point_coords_l fn hi
  simp only [dj_point_env_l fn hi e he, Formula.satisfies_conj_iff]

theorem dj_holds_neg_l (Z : M.Models ZF) {U a X D : M.Domain}
    (oa : M.IsOrdinal a) (hX : Ja_value_d U a X) (hD : M.mem D X) (hU : Sf_ultra_d X D U)
    {n} {f : Fin n → M.Domain} (hf : ∀ j, M.mem (f j) X) (fn : ∀ j, Fn0_d D X (f j))
    (φ : Formula 1 n) (hd : φ.IsDelta0) (hc : φ.FreeClosed) :
    Dj_holds_d U f (.neg φ) ↔ ¬ Dj_holds_d U f φ := by
  obtain_dep ⟨T, hT, ht⟩ := dj_trace_l Z oa hX hD f hf φ hd hc
  refine (dj_large_congr_l hU.base (fun i hi => ?_)).trans
    (dj_large_not_l (ZF.modelsKP Z) hU (ja_value_closed_l (ZF.models_kpi_l Z) oa hX).1 hD hT ht)
  obtain_dep ⟨e, he⟩ := dj_point_coords_l fn hi
  simp only [dj_point_env_l fn hi e he, Formula.satisfies_neg_iff]

noncomputable abbrev Dj_quotient_l (Z : M.Models ZF) {D X U R c G p C T : M.Domain}
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R c G p C T) : Structure.{u} :=
  smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := T) h.code.2.1

def Dj_transfer_d (Z : M.Models ZF) {D X U R c G p C T : M.Domain}
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R c G p C T)
    {n} (φ : Formula 1 n) : Prop :=
  ∀ f : Fin n → M.Domain, ∀ ρ : Env (Dj_quotient_l Z h) n,
    (∀ j, Rd_entry_d (f j) (ρ.bound j).val p) →
      (Formula.satisfies ρ φ ↔ Dj_holds_d U f φ)

theorem dj_transfer_congr_l {Z : M.Models ZF} {D X U R c G p C T : M.Domain}
    {h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R c G p C T}
    {n} {φ ψ : Formula 1 n} (tr : Dj_transfer_d Z h φ)
    (e : ∀ {N : Structure.{u}} (ρ : Env N n), Formula.satisfies ρ ψ ↔ Formula.satisfies ρ φ) :
    Dj_transfer_d Z h ψ :=
  fun f ρ hρ => (e ρ).trans ((tr f ρ hρ).trans (dj_holds_congr_l e).symm)

theorem dj_transfer_mem_l (Z : M.Models ZF) {D X U R c G p C T : M.Domain}
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R c G p C T)
    (hr : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y)
    (hU : Base_d D U) {n} (s t : Term n) (hs : s.freeSupport = []) (ht : t.freeSupport = []) :
    Dj_transfer_d Z h (.mem s t) := by
  cases s with
  | free x => cases hs
  | bound s =>
    cases t with
    | free x => cases ht
    | bound t =>
      intro f ρ hρ
      have fn j := h.map.functions (f j) (h.map.projection.input_mem_of_pairMember (hρ j))
      rw [Formula.satisfies_mem_iff]
      change Rd_entry_d (ρ.bound s).val (ρ.bound t).val T ↔ Dj_holds_d U f _
      refine (h.relation (f s) (f t) _ _ (hρ s) (hρ t)).trans ?_
      apply exists_congr
      intro A
      refine and_congr_right fun hA => forall_congr' fun i => imp_congr_right fun hi => ?_
      obtain_dep ⟨e, he⟩ := dj_point_coords_l fn (hU.bounds A hA i hi)
      rw [dj_point_env_l fn (hU.bounds A hA i hi) e he, Formula.satisfies_mem_iff]
      change (∃ x, M.mem x X ∧ ∃ y, M.mem y X ∧ Rd_entry_d i x (f s) ∧ Rd_entry_d i y (f t) ∧
        Rd_entry_d x y R) ↔ M.mem (e s) (e t)
      constructor
      · rintro ⟨x, hx, y, hy, hix, hiy, hxy⟩
        have ex := (fn s).2.2 i (hU.bounds A hA i hi) x hx (e s) ((fn s).bound_l (he s)).2 hix (he s)
        have ey := (fn t).2.2 i (hU.bounds A hA i hi) y hy (e t) ((fn t).bound_l (he t)).2 hiy (he t)
        exact ex ▸ ey ▸ ((hr x y).mp hxy).2.2
      · exact fun hm => ⟨e s, ((fn s).bound_l (he s)).2, e t, ((fn t).bound_l (he t)).2, he s, he t,
          (hr (e s) (e t)).mpr ⟨((fn s).bound_l (he s)).2, ((fn t).bound_l (he t)).2, hm⟩⟩

theorem dj_transfer_and_l (Z : M.Models ZF) {D X U R c G p C T : M.Domain}
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R c G p C T) (hU : Base_d D U)
    {n} {φ ψ : Formula 1 n} (u : Dj_transfer_d Z h φ) (v : Dj_transfer_d Z h ψ) :
    Dj_transfer_d Z h (.conj φ ψ) := by
  intro f ρ hρ
  have fn j := h.map.functions (f j) (h.map.projection.input_mem_of_pairMember (hρ j))
  exact (Formula.satisfies_conj_iff ..).trans ((and_congr (u f ρ hρ) (v f ρ hρ)).trans
    (dj_holds_and_l hU fn φ ψ).symm)

theorem dj_transfer_neg_l (Z : M.Models ZF) {U a X D R c G p C T : M.Domain}
    (oa : M.IsOrdinal a) (hX : Ja_value_d U a X) (hD : M.mem D X) (hU : Sf_ultra_d X D U)
    (hG : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d D X f)
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R c G p C T)
    {n} {φ : Formula 1 n} (hd : φ.IsDelta0) (hc : φ.FreeClosed) (u : Dj_transfer_d Z h φ) :
    Dj_transfer_d Z h (.neg φ) := by
  intro f ρ hρ
  have data j := (hG (f j)).mp (h.map.projection.input_mem_of_pairMember (hρ j))
  exact (Formula.satisfies_neg_iff ..).trans ((not_congr (u f ρ hρ)).trans
    (dj_holds_neg_l Z oa hX hD hU (fun j => (data j).1) (fun j => (data j).2) φ hd hc).symm)

private theorem dj_point_forget_l {n} {g : M.Domain} {f : Fin n → M.Domain}
    (t : Term n) (φ : Formula 1 (n+1)) (i : M.Domain)
    (h : Dj_point_d (Fin.cases g f) (.conj (.mem .newest t.weaken) φ) i) :
    Dj_point_d f (Formula.existsMem t φ) i := by
  obtain_dep ⟨e, he, hm⟩ := h
  let ρ : Env M n := ⟨fun j => e j.succ, fun _ => i⟩
  have eq : ρ.push (e 0) = (⟨e, fun _ => i⟩ : Env M (n+1)) := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (fun _ => rfl)), rfl⟩
  have hm : Formula.satisfies (ρ.push (e 0)) (.conj (.mem .newest t.weaken) φ) := eq.symm ▸ hm
  obtain_dep ⟨guard, body⟩ := (Formula.satisfies_conj_iff ..).mp hm
  refine ⟨ρ.bound, fun j => ?_, (Formula.satisfies_existsMem_iff ..).mpr ⟨e 0, ?_, body⟩⟩
  · simpa only [ρ, Fin.cases_succ] using he j.succ
  · simpa only [Formula.satisfies_mem_iff, Definitional.Term.eval_newest, Definitional.Term.eval_weaken] using guard

theorem dj_transfer_exists_l (Z : M.Models ZF) {U a X D R c G p C T : M.Domain}
    (oa : M.IsOrdinal a) (hX : Ja_value_d U a X) (hD : M.mem D X) (hU : Sf_ultra_d X D U)
    (hG : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d D X f)
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R c G p C T)
    (hr : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y)
    {n} (t : Term n) (ht : t.freeSupport = []) (φ : Formula 1 (n+1))
    (hd : φ.IsDelta0) (hc : φ.FreeClosed) (body : Dj_transfer_d Z h φ) :
    Dj_transfer_d Z h (Formula.existsMem t φ) := by
  let θ : Formula 1 (n+1) := .conj (.mem .newest t.weaken) φ
  have trθ : Dj_transfer_d Z h θ := dj_transfer_and_l Z h hU.base
    (dj_transfer_mem_l Z h hr hU.base .newest t.weaken rfl ((Definitional.Term.freeSupport_weaken _).trans ht)) body
  intro f ρ rep
  have assign (g : M.Domain) (v : (Dj_quotient_l Z h).Domain) (gv : Rd_entry_d g v.val p) :
      ∀ j, Rd_entry_d (Fin.cases g f j) ((ρ.push v).bound j).val p := by
    intro j
    induction j using Fin.cases with
    | zero => exact gv
    | succ j => simpa only [Fin.cases_succ, Env.push, fin_cases_succ] using rep j
  have tr g v (hgv : Rd_entry_d g v.val p) :
      Formula.satisfies (ρ.push v) θ ↔ Dj_holds_d U (Fin.cases g f) θ :=
    trθ _ _ (assign g v hgv)
  rw [Formula.satisfies_existsMem_iff]
  constructor
  · rintro ⟨v, hv, hs⟩
    obtain_dep ⟨g, hg⟩ := (h.map.range v.val).mp v.property
    obtain_dep ⟨A, hA, test⟩ := (tr g v hg).mp ((Formula.satisfies_conj_iff ..).mpr
      ⟨(Formula.satisfies_mem_iff ..).mpr (by simpa only [Definitional.Term.eval_newest, Definitional.Term.eval_weaken] using hv), hs⟩)
    exact ⟨A, hA, fun i hi => dj_point_forget_l t φ i (test i hi)⟩
  · intro hs
    have hf j := ((hG (f j)).mp (h.map.projection.input_mem_of_pairMember (rep j))).1
    obtain_dep ⟨B, hB, read⟩ := dj_trace_l Z oa hX hD f hf (Formula.existsMem t φ) (.existsMem _ hd)
      ((Formula.existsMem_freeClosed t φ).mpr ⟨ht, hc⟩)
    have hBU := (dj_large_trace_l hU hB read).mpr hs
    obtain_dep ⟨g, hg, fn, chosen⟩ := dj_choose_witness_l Z oa hX hD hB (fun i hi => ((read i).mp hi).1)
      f hf t ht φ hd hc (fun i hi => ((read i).mp hi).2)
    obtain_dep ⟨V, hV, hgv⟩ := h.map.projection.2.2 g ((hG g).mpr ⟨hg, fn⟩)
    let v : (Dj_quotient_l Z h).Domain := ⟨V, hV⟩
    obtain_dep ⟨guard, child⟩ := (Formula.satisfies_conj_iff ..).mp ((tr g v hgv).mpr ⟨B, hBU, chosen⟩)
    refine ⟨v, ?_, child⟩
    simpa only [Formula.satisfies_mem_iff, Definitional.Term.eval_newest, Definitional.Term.eval_weaken] using guard

theorem dj_transfer_forall_l (Z : M.Models ZF) {U a X D R c G p C T : M.Domain}
    (oa : M.IsOrdinal a) (hX : Ja_value_d U a X) (hD : M.mem D X) (hU : Sf_ultra_d X D U)
    (hG : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d D X f)
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R c G p C T)
    (hr : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y)
    {n} (t : Term n) (ht : t.freeSupport = []) (φ : Formula 1 (n+1))
    (hd : φ.IsDelta0) (hc : φ.FreeClosed) (body : Dj_transfer_d Z h φ) :
    Dj_transfer_d Z h (Formula.forallMem t φ) := by
  classical
  have hn := dj_transfer_neg_l Z oa hX hD hU hG h hd hc body
  have hex := dj_transfer_exists_l Z oa hX hD hU hG h hr t ht (.neg φ) (.neg hd) hc hn
  refine dj_transfer_congr_l (dj_transfer_neg_l Z oa hX hD hU hG h (.existsMem _ (.neg hd))
    ((Formula.existsMem_freeClosed t (.neg φ)).mpr ⟨ht, hc⟩) hex) fun ρ => ?_
  simp only [Formula.satisfies_forallMem_iff, Formula.satisfies_neg_iff, Formula.satisfies_existsMem_iff,
    not_exists, not_and, Classical.not_not]

theorem dj_transfer_subset_l (Z : M.Models ZF) {U a X D R c G p C T : M.Domain}
    (oa : M.IsOrdinal a) (hX : Ja_value_d U a X) (hD : M.mem D X) (hU : Sf_ultra_d X D U)
    (hG : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d D X f)
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R c G p C T)
    (hr : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y)
    {n} (s t : Term n) (hs : s.freeSupport = []) (ht : t.freeSupport = []) :
    Dj_transfer_d Z h (Formula.subset s t) := by
  have hm := dj_transfer_mem_l Z h hr hU.base .newest t.weaken rfl ((Definitional.Term.freeSupport_weaken _).trans ht)
  refine dj_transfer_congr_l (dj_transfer_forall_l Z oa hX hD hU hG h hr s hs
    (.mem .newest t.weaken) (.mem _ _) ⟨rfl, (Definitional.Term.freeSupport_weaken _).trans ht⟩ hm) fun ρ => ?_
  simp only [Formula.satisfies_subset_iff, Formula.satisfies_forallMem_iff, Formula.satisfies_mem_iff,
    Definitional.Term.eval_newest, Definitional.Term.eval_weaken]

theorem dj_transfer_eq_l (Z : M.Models ZF) {U a X D R c G p C T : M.Domain}
    (oa : M.IsOrdinal a) (hX : Ja_value_d U a X) (hD : M.mem D X) (hU : Sf_ultra_d X D U)
    (hG : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d D X f)
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R c G p C T)
    (hr : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y)
    {n} (s t : Term n) (hs : s.freeSupport = []) (ht : t.freeSupport = []) :
    Dj_transfer_d Z h (Formula.extensionalEq s t) := by
  refine dj_transfer_congr_l (dj_transfer_and_l Z h hU.base
    (dj_transfer_subset_l Z oa hX hD hU hG h hr s t hs ht)
    (dj_transfer_subset_l Z oa hX hD hU hG h hr t s ht hs)) fun ρ => ?_
  simp only [Formula.satisfies_extensionalEq_iff, Formula.satisfies_conj_iff, Formula.satisfies_subset_iff]
  exact ⟨fun h => ⟨fun i => (h i).mp, fun i => (h i).mpr⟩, fun ⟨h, g⟩ i => ⟨h i, g i⟩⟩

private theorem dj_transfer_imp_l (Z : M.Models ZF) {U a X D R c G p C T : M.Domain}
    (oa : M.IsOrdinal a) (hX : Ja_value_d U a X) (hD : M.mem D X) (hU : Sf_ultra_d X D U)
    (hG : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d D X f)
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R c G p C T)
    {n} {φ ψ : Formula 1 n} (df : φ.IsDelta0) (dg : ψ.IsDelta0) (cf : φ.FreeClosed) (cg : ψ.FreeClosed)
    (hf : Dj_transfer_d Z h φ) (hg : Dj_transfer_d Z h ψ) : Dj_transfer_d Z h (.imp φ ψ) := by
  classical
  have ng := dj_transfer_neg_l Z oa hX hD hU hG h dg cg hg
  refine dj_transfer_congr_l (dj_transfer_neg_l Z oa hX hD hU hG h (.conj df (.neg dg)) ⟨cf, cg⟩
    (dj_transfer_and_l Z h hU.base hf ng)) fun ρ => ?_
  simp only [Formula.satisfies_imp_iff, Formula.satisfies_neg_iff, Formula.satisfies_conj_iff,
    not_and, Classical.not_not]

/-- 原层内代表构成的实际超幂满足有界 Łoś 等价。 -/
theorem dj_los_delta_l (Z : M.Models ZF) {U a X D R c G p C T : M.Domain}
    (oa : M.IsOrdinal a) (hX : Ja_value_d U a X) (hD : M.mem D X) (hU : Sf_ultra_d X D U)
    (hG : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d D X f)
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R c G p C T)
    (hr : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y)
    {n} {φ : Formula 1 n} (hd : φ.IsDelta0) (hc : φ.FreeClosed) : Dj_transfer_d Z h φ := by
  induction hd with
  | falsum =>
    intro f ρ rep
    rw [Formula.satisfies_falsum_iff]
    exact ⟨False.elim, fun ⟨A, hA, test⟩ => by
      obtain_dep ⟨i, hi⟩ := hU.proper A hA
      obtain_dep ⟨e, _, hm⟩ := test i hi
      exact (Formula.satisfies_falsum_iff (⟨e, fun _ => i⟩ : Env M _)).mp hm⟩
  | truth =>
    intro f ρ rep
    rw [Formula.satisfies_truth_iff]
    refine ⟨fun _ => ⟨D, hU.base.top, fun i hi => ?_⟩, fun _ => trivial⟩
    obtain_dep ⟨e, he⟩ := dj_point_coords_l (fun j => h.map.functions (f j)
      (h.map.projection.input_mem_of_pairMember (rep j))) hi
    exact ⟨e, he, (Formula.satisfies_truth_iff (⟨e, fun _ => i⟩ : Env M _)).mpr trivial⟩
  | mem s t => balance [dj_transfer_mem_l, hU.base, hc.1, hc.2]
  | atom sym stage args =>
    cases sym with
    | extensionalEq =>
      refine dj_transfer_congr_l (dj_transfer_eq_l Z oa hX hD hU hG h hr (args 0) (args 1) (hc 0) (hc 1)) fun ρ => ?_
      rw [Formula.satisfies_atom_extensionalEq_iff, Formula.satisfies_extensionalEq_iff]
    | subset =>
      refine dj_transfer_congr_l (dj_transfer_subset_l Z oa hX hD hU hG h hr (args 0) (args 1) (hc 0) (hc 1)) fun ρ => ?_
      rw [Formula.satisfies_atom_subset_iff, Formula.satisfies_subset_iff]
  | neg hd ih => exact dj_transfer_neg_l Z oa hX hD hU hG h hd hc (ih hc)
  | conj df dg hf hg => exact dj_transfer_and_l Z h hU.base (hf hc.1) (hg hc.2)
  | disj df dg hf hg =>
    classical
    have nf := dj_transfer_neg_l Z oa hX hD hU hG h df hc.1 (hf hc.1)
    have ng := dj_transfer_neg_l Z oa hX hD hU hG h dg hc.2 (hg hc.2)
    refine dj_transfer_congr_l (dj_transfer_neg_l Z oa hX hD hU hG h (.conj (.neg df) (.neg dg)) hc
      (dj_transfer_and_l Z h hU.base nf ng)) fun ρ => ?_
    simp only [Formula.satisfies_disj_iff, Formula.satisfies_conj_iff, Formula.satisfies_neg_iff]
    exact ⟨fun h hn => h.elim hn.1 hn.2,
      fun h => Classical.byContradiction fun hn => h ⟨fun x => hn (Or.inl x), fun y => hn (Or.inr y)⟩⟩
  | imp df dg hf hg => balance [dj_transfer_imp_l, (hf hc.1), (hg hc.2), hc.1, hc.2]
  | iff df dg hf hg =>
    have left := dj_transfer_imp_l Z oa hX hD hU hG h df dg hc.1 hc.2 (hf hc.1) (hg hc.2)
    have right := dj_transfer_imp_l Z oa hX hD hU hG h dg df hc.2 hc.1 (hg hc.2) (hf hc.1)
    refine dj_transfer_congr_l (dj_transfer_and_l Z h hU.base left right) fun ρ => ?_
    simp only [Formula.satisfies_iff_iff, Formula.satisfies_conj_iff, Formula.satisfies_imp_iff, iff_iff_implies_and_implies]
  | forallMem t hd ih =>
    obtain ⟨ht, hc⟩ := (Formula.forallMem_freeClosed ..).mp hc
    balance [dj_transfer_forall_l, (ih hc)]
  | existsMem t hd ih =>
    obtain ⟨ht, hc⟩ := (Formula.existsMem_freeClosed ..).mp hc
    balance [dj_transfer_exists_l, (ih hc)]

/-- 有界 Łoś 与商核一起证明实际超幂的外延性。 -/
theorem dj_quotient_extensional_l (Z : M.Models ZF) {U a X D R c G p C T : M.Domain}
    (oa : M.IsOrdinal a) (hX : Ja_value_d U a X) (hD : M.mem D X) (hU : Sf_ultra_d X D U)
    (hG : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d D X f)
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R c G p C T)
    (hr : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y) :
    Extensional (Dj_quotient_l Z h) := by
  constructor
  intro x y same
  obtain_dep ⟨f, hf⟩ := (h.map.range x.val).mp x.property
  obtain_dep ⟨g, hg⟩ := (h.map.range y.val).mp y.property
  let ρ : Env (Dj_quotient_l Z h) 2 := ⟨Fin.cases x (fun _ => y), fun _ => x⟩
  let F : Fin 2 → M.Domain := Fin.cases f (fun _ => g)
  have rep : ∀ j, Rd_entry_d (F j) (ρ.bound j).val p := Fin.cases hf (fun _ => hg)
  have tr := dj_transfer_eq_l Z oa hX hD hU hG h hr (.bound 0 : Term 2) (.bound 1) rfl rfl
  have sat : Formula.satisfies ρ (Formula.extensionalEq (.bound 0) (.bound 1)) :=
    (Formula.satisfies_extensionalEq_iff ..).mpr same
  obtain_dep ⟨A, hA, test⟩ := (tr F ρ rep).mp sat
  apply Subtype.ext
  apply (rp_kernel_l (kp_pair_l (ZF.modelsKP Z)) Z.1 hU.base h.map hf hg).mpr
  refine ⟨A, hA, fun i hi => ?_⟩
  obtain_dep ⟨e, he, sat⟩ := test i hi
  have eq : e 0 = e 1 := (Formula.satisfies_extensionalEq_iff_eq Z.1 ..).mp sat
  have hix := he 0
  exact ⟨e 0, ((h.map.functions f (h.map.projection.input_mem_of_pairMember hf)).bound_l hix).2,
    hix, eq.symm ▸ he 1⟩

/-- 第一步的良基性给出同一实际商关系的 Mostowski 坍塌。 -/
theorem dj_collapse_l (Z : M.Models ZF) {U a X D R c G p C T : M.Domain}
    (oa : M.IsOrdinal a) (hX : Ja_value_d U a X) (hD : M.mem D X) (hU : Sf_ultra_d X D U)
    (hG : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d D X f)
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R c G p C T)
    (hr : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y)
    (wf : Wf_rel_d C T) : ∃ Y F, Wc_iso_d C T Y F := by
  have ext := dj_quotient_extensional_l Z oa hX hD hU hG h hr
  exact wc_iso_exists_l (ZF.modelsKP Z) (ZF.separates_l Z) wf fun x hx y hy e =>
    congrArg Subtype.val (ext.eq_of_same_members ⟨x, hx⟩ ⟨y, hy⟩ (fun z => e z.val z.property))

end YesMetaZFC.SetTheory.InnerModel
