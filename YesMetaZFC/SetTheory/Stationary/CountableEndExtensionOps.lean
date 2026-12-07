import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullChainClosed

/-! # 端延伸评价壳中的实际复合与坐标图

值域、函数复合及二坐标投影均先在 Hχ 中实际构造，再用有界公式反射入旧壳。
这些图使任意两份单点评价壳都有同一有限配对参数下的共同评价壳。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 两个坐标用同一规格表达；非配对输入只要求函数总定义。 -/
noncomputable def Ce_coord_d (i : Bool) (D f : M.Domain) : Prop := Fn0_d D D f ∧
  ∀ a, M.mem a D → ∀ b, M.mem b D → ∀ p, M.mem p D →
    KPair_d M p a b → Rd_entry_d p (if i then a else b) f

variable (i : Bool) in
set_predicate ce_coord_native_d / ce_coord_m (D f) in M using i satisfies ce_coord_native_sat_l :=
  ⟪fn0_sat_l(D, D, f) ∧ ∀ x2 ∈ D,  ∀ x3 ∈ D,  ∀ x4 ∈ D, kpair0_sat_l(x4, x2, x3) →
    rd_entry0_sat_l(x4, (if i then x2 else x3), f)⟫

@[simp] theorem ce_coord_closed_l {n} (i : Bool) (D f : Term n)
    (hD : D.freeSupport = []) (hf : f.freeSupport = []) : (ce_coord_m i D f).FreeClosed := by
  cases i <;> simp -implicitDefEqProofs [ce_coord_m, Definitional.Formula.FreeClosed, hD, hf]

theorem ce_coord_delta_l {n} (i : Bool) (D f : Term n) : Formula.IsDelta0 (ce_coord_m i D f) :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (kpair0_delta_l ..) (rd_entry0_delta_l ..)))))

theorem ce_coord_sat_l (hE : Extensional M) {n} (ρ : Env M n) (i : Bool) (D f : Term n) :
    Formula.satisfies ρ (ce_coord_m i D f) ↔ Ce_coord_d i (D.eval ρ) (f.eval ρ) := by
  cases i <;> simp only [ce_coord_m, Ce_coord_d, Formula.satisfies_conj_iff,
    Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff, fn0_sat_l hE,
    kpair0_sat_l hE, rd_entry0_sat_l hE, Bool.false_eq_true, ↓reduceIte,
    Definitional.Term.eval_weaken] <;> rfl

theorem ce_coord_exists_l (hZF : M.Models ZF) (i : Bool) {D : M.Domain}
    (ne : ∃ a, M.mem a D) : ∃ f, Ce_coord_d i D f := by
  obtain_dep ⟨o,ho⟩ := ne
  let ρ : Env M 2 := ⟨Fin.cases o (fun _ => D), fun _ => o⟩
  let φ : BinarySchema 2 := {
    code := closedₛ[by cases i <;> simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]] .disj
      (Formula.existsMem (.bound 3) (Formula.existsMem (.bound 4)
        (.conj (kpair0_m (.bound 3) (.bound 1) .newest)
          (Formula.extensionalEq (.bound 2) (if i then .bound 1 else .newest)))))
      (.conj (.neg (Formula.existsMem (.bound 3) (Formula.existsMem (.bound 4)
        (kpair0_m (.bound 3) (.bound 1) .newest)))) (Formula.extensionalEq .newest (.bound 2))) }
  have read p y : φ.denote ρ p y ↔
      (∃ a, M.mem a D ∧ ∃ b, M.mem b D ∧ KPair_d M p a b ∧ y = (if i then a else b)) ∨
      (¬∃ a, M.mem a D ∧ ∃ b, M.mem b D ∧ KPair_d M p a b) ∧ y = o := by
    cases i <;> simp only [φ, schema_eval, Formula.satisfies_disj_iff,
      Formula.satisfies_conj_iff, Formula.satisfies_neg_iff, Formula.satisfies_existsMem_iff,
      kpair0_sat_l hZF.1, Formula.satisfies_extensionalEq_iff_eq hZF.1,
      Bool.false_eq_true, ↓reduceIte] <;> rfl
  obtain_dep ⟨f,fn,graph⟩ := ZF.exists_setFunctionFromTo_of_denote hZF (kp_pair_l (ZF.modelsKP hZF))
    φ ρ (source := D) (target := D)
    (fun p _ => by
      by_cases h : ∃ a, M.mem a D ∧ ∃ b, M.mem b D ∧ KPair_d M p a b
      · obtain_dep ⟨a,ha,b,hb,hp⟩ := h
        exact ⟨if i then a else b, (read p _).mpr (Or.inl ⟨a,ha,b,hb,hp,rfl⟩)⟩
      · exact ⟨o,(read p o).mpr (Or.inr ⟨h,rfl⟩)⟩)
    (fun p _ y z hy hz => by
      rcases (read p y).mp hy with ⟨a,ha,b,hb,hp,rfl⟩ | ⟨ny,rfl⟩ <;>
        rcases (read p z).mp hz with ⟨a',ha',b',hb',hp',rfl⟩ | ⟨nz,rfl⟩
      · obtain ⟨rfl,rfl⟩ := kpair_injective_l M hp hp'; rfl
      · exact (nz ⟨a,ha,b,hb,hp⟩).elim
      · exact (ny ⟨a',ha',b',hb',hp'⟩).elim
      · rfl)
    (fun p y _ hy => by
      rcases (read p y).mp hy with ⟨a,ha,b,hb,_,rfl⟩ | ⟨_,rfl⟩
      · cases i <;> assumption
      · exact ho)
  exact ⟨f,fn0_of_function_l (ZF.modelsKP hZF) fn, fun a ha b hb p hp pair =>
    (graph p _).mpr ⟨hp,(read p _).mpr (Or.inl ⟨a,ha,b,hb,pair,rfl⟩)⟩⟩

variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω χ H c R X d S : M.Domain}
  (hω : M.IsOmega ω)
  (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) χ)
  (above : M.mem ω χ) (hH : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) χ H)
  (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) c H R)
  (sub : Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) c d H R X S)
  (elem : Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω c d)
include hω regular above hH model sub elem

/-- 坐标图由唯一的配对坐标实际构造；入壳反射只需参数 D。 -/
theorem ce_coord_mem_l {D : M.Domain} (hDX : M.mem D X) (ne : ∃ a, M.mem a D) (i : Bool) :
    ∃ f, M.mem f X ∧ Ce_coord_d i D f := by
  obtain_dep ⟨f,coord⟩ := ce_coord_exists_l Z i ne
  have trans := ZF.h_transitive_l I Z hH
  have hfH := ZFC.h_function_l hZFC hω regular above hH (sub.subset D hDX)
    (fn0_function_l (ZF.modelsKP Z) (coord.1.mono_target_l (trans D (sub.subset D hDX))))
  let ρ : Env M 1 := ⟨fun _ => D, fun _ => D⟩
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ ce_coord_m i (.bound 1) .newest
    delta0 := deltaₛ ce_coord_delta_l .. }
  have read f : φ.toUnarySchema.denote ρ f ↔ Ce_coord_d i D f := readₛ ce_coord_sat_l Z.1 ..
  obtain_dep ⟨g,hg,h⟩ := mh_delta_witness_l I Z hω trans model sub elem φ ρ
    (fun _ => hDX) hfH ((read f).mpr coord)
  exact ⟨g,hg,(read g).mp h⟩

theorem ce_range_mem_l {D f : M.Domain} (hfX : M.mem f X) (fn : Fn0_d D H f) :
    ∃ C, M.mem C X ∧ M.IsRangeOf I C f := by
  obtain_dep ⟨C,range⟩ := ZF.exists_range_of_setFunction Z I (fn0_function_l (ZF.modelsKP Z) fn).1
    (fn0_function_l (ZF.modelsKP Z) fn).2.1
  have algebra := sc_h_algebra_l hZFC hω regular above hH
  obtain_dep ⟨U,hUH,hu⟩ := algebra.union f (sub.subset f hfX)
  obtain_dep ⟨V,hVH,hv⟩ := algebra.union U hUH
  have hCH := ZF.h_subsets_l I Z regular.isLimitOrdinal hH hVH C
    (fun x hx => ((range x).mp hx).elim fun a ax => (rd_entry_bound_l hu hv ax).2)
  let ρ : Env M 1 := ⟨fun _ => f,fun _ => f⟩
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ rd_graph_m .range (.bound 1) (.bound 1) (.bound 1) .newest
    delta0 := deltaₛ rd_graph_delta_l .. }
  have read C : φ.toUnarySchema.denote ρ C ↔ M.IsRangeOf I C f :=
    readₛ rd_graph_sat_l (ZF.modelsKP Z) (ρ.push C) .range (.bound 1) (.bound 1) (.bound 1) .newest
  obtain_dep ⟨C',hC',hr⟩ := mh_delta_witness_l I Z hω (ZF.h_transitive_l I Z hH) model sub elem φ ρ
    (fun _ => hfX) hCH ((read C).mpr range)
  exact ⟨C',hC',(read C').mp hr⟩

theorem ce_comp_mem_l {D E p f : M.Domain} (hDX : M.mem D X) (hEX : M.mem E X)
    (hpX : M.mem p X) (hfX : M.mem f X)
    (fp : Fn0_d D E p) (ff : Fn0_d E H f) : ∃ g, M.mem g X ∧ Cp0_d D E H p f g := by
  obtain_dep ⟨C,hCX,range⟩ := ce_range_mem_l hZFC hω regular above hH model sub elem hfX ff
  have fc : Fn0_d E C f := ff.retarget_l (fun {a} {x} ax => (range x).mpr ⟨a,ax⟩)
  obtain_dep ⟨g,comp⟩ := cp0_exists_l (ZF.modelsKP Z) fp fc
  have hCH := sub.subset C hCX
  have trans := ZF.h_transitive_l I Z hH
  have hgH := ZFC.h_function_l hZFC hω regular above hH (sub.subset D hDX)
    (fn0_function_l (ZF.modelsKP Z) (comp.1.mono_target_l (trans C hCH)))
  let ρ : Env M 5 := ⟨fun i => [f,p,C,E,D].get i,fun _ => D⟩
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ cp0_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
    delta0 := deltaₛ cp0_delta_l .. }
  have read g : φ.toUnarySchema.denote ρ g ↔ Cp0_d D E C p f g := readₛ cp0_sat_l Z.1 ..
  obtain_dep ⟨g',hgX,hg⟩ := mh_delta_witness_l I Z hω trans model sub elem φ ρ
    (Fin.cases hfX (Fin.cases hpX (Fin.cases hCX (Fin.cases hEX
      (Fin.cases hDX (fun i => Fin.elim0 i)))))) hgH ((read g).mpr comp)
  exact ⟨g',hgX,cp0_mono_l (trans C hCH) ((read g').mp hg)⟩

/-- 一个配对参数同时容纳两个评价壳；共同上界仍是实际单点评价壳。 -/
theorem ce_pair_stage_l {D a b p A B E : M.Domain} (hDX : M.mem D X)
    (ha : M.mem a D) (hb : M.mem b D) (hp : M.mem p D) (pair : KPair_d M p a b)
    (ea : Mh_eval_d D H X a A) (eb : Mh_eval_d D H X b B) (ep : Mh_eval_d D H X p E) :
    M.MemberSubset A E ∧ M.MemberSubset B E := by
  have incl (i : Bool) {v V} (ev : Mh_eval_d D H X v V) (hv : v = if i then a else b) :
      M.MemberSubset V E := by
    obtain_dep ⟨q,hqX,coord⟩ := ce_coord_mem_l hZFC hω regular above hH model sub elem hDX ⟨a,ha⟩ i
    have point : Rd_entry_d p v q := hv ▸ coord.2 a ha b hb p hp pair
    intro y hy
    obtain_dep ⟨f,hfX,fn,edge⟩ := (ev y).mp hy
    obtain_dep ⟨g,hgX,comp⟩ := ce_comp_mem_l hZFC hω regular above hH model sub elem hDX hDX hqX hfX coord.1 fn
    exact (ep y).mpr ⟨g,hgX,comp.1,(comp.value_l coord.1 fn point).mpr edge⟩
  exact ⟨incl true ea rfl,incl false eb rfl⟩

end YesMetaZFC.SetTheory.Stationary
