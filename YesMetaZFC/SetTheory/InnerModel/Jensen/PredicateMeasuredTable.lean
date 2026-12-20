import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredQuantifier

/-! # 有限等级运算在前驱上给出的关系代数

每张表都直接在宏后继中分离。代数复合先对齐两个程序的等级，再升一级；
测度投影和布尔组合可沿用原等级。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {ω d U W Y P G n m R S x : M.Domain}
  {D E : M.Domain → M.Domain → Prop}

variable (e : Extensional M) in
set_predicate Ra_finite_tables_d / ra_finite_tables_m (W Y P G) in M using e :=
  ⟪∀ R, R ∈ G ↔ R ∈ Y ∧ ∃ n F, rd_entry0_sat_l(n,F,P) ∧ ∃ a ∈ W, ∀ p ∈ W, ∀ x y,
    kpair0_sat_l(p,x,y) → (Ra_pos_d(W,F,a,p) ↔ rd_entry0_sat_l(x,y,R))⟫

theoremₛ ra_finite_tables_l (Z : M.Models ZF) (W Y P : M.Domain) : ∃ G, Ra_finite_tables_d W Y P G := by
  obtainₛ G,rows := ⟪R ∈ Y | ∃ n F, rd_entry0_sat_l(n,F,P) ∧ ∃ a ∈ W, ∀ p ∈ W, ∀ x y,
    kpair0_sat_l(p,x,y) → (Ra_pos_d(W,F,a,p) ↔ rd_entry0_sat_l(x,y,R))⟫
  exact ⟨G,rows⟩

theoremₛ Ra_finite_tables_d.program_l (h : Ra_finite_tables_d W Y P G) (rg : M.mem R G) :
    ∃ n, Ra_binary_d W P n (fun x y => Rd_entry_d x y R) := by
  obtain_dep ⟨n,F,nf,a,aw,test⟩ := ((h R).mp rg).2
  exact ⟨n,F,nf,a,aw,fun p x y pw => test p pw x y⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
variable (t : Ra_measured_m k ω d U W Y P) (h : Ra_finite_tables_d W Y P G)
local_alias "Good" => Rj_rel_d W (fun r => M.mem r G)
include t

theoremₛ Ra_binary_d.align_l (a : Ra_binary_d W P n D) (b : Ra_binary_d W P m E) :
    ∃ i, M.mem i ω ∧ Ra_binary_d W P i D ∧ Ra_binary_d W P i E := by
  have nw := a.index_l Z t
  have mw := b.index_l Z t
  rcases (t.omega.isOrdinal k).compare_eq_l Z.1 nw mw with rfl | nm | mn
  · exact ⟨n,nw,a,b⟩
  · exact ⟨m,mw,a.lift_l Z t mw nm,b⟩
  · exact ⟨n,nw,a,b.lift_l Z t nw mn⟩

include h

theoremₛ Ra_binary_d.table_l (a : Ra_binary_d W P n D) : Good D := by
  obtain_dep ⟨F,nf,p,pw,run⟩ := a
  have d := t.tables_l Z
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 2)
      (.conj (kpair0_m .newest (.bound 2) (.bound 1)) (ra_pos_m (.bound 3) (.bound 4) (.bound 5) .newest))
    delta0 := deltaₛ .existsMem _ (.conj (kpair0_delta_l ..) (ra_pos_delta_l ..)) }
  let ρ : Env M 3 := ⟨Fin.cases W (Fin.cases F (fun _ => p)),fun _ => W⟩
  have sat x y : φ.denote ρ x y ↔ ∃ q, M.mem q W ∧ KPair_d M q x y ∧ Ra_pos_d W F p q := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,ra_pos_sat_l Z.1]
    rfl
  have py := (ja_step_spec_l (ZF.models_kpi_l Z) t.step).2.1 p pw
  obtain_dep ⟨B,by',rows⟩ := d.table_l k φ ρ (Fin.cases (d.self_l k)
    (Fin.cases (t.enclosed_l Z nf) (fun _ => d.subset_l k py (d.trans p pw))))
  have val x (xw : M.mem x W) y (yw : M.mem y W) : Rd_entry_d x y B ↔ D x y := by
    rw [rows.entry_l k,and_iff_right xw,and_iff_right yw,sat]
    refine ⟨fun ⟨_,qw,xy,ok⟩ => (run qw xy).mp ok,fun ok => ?_⟩
    obtain_dep ⟨q,qw,xy⟩ := (t.base_l Z).closed.pair_l k xw yw
    exact ⟨q,qw,xy,(run qw xy).mpr ok⟩
  refine ⟨B,(h B).mpr ⟨by',n,F,nf,p,pw,?_⟩,val⟩
  intro q qw x y xy
  obtain ⟨xw,yw⟩ := xy.mem_l M (t.base_l Z).trans qw
  exact (run qw xy).trans (val x xw y yw).symm

theoremₛ Ra_finite_tables_d.algebra_l : Rj_algebra_d ω W (fun r => M.mem r G) := by
  have base := t.base_l Z
  obtain_dep ⟨z,_,zw⟩ := t.omega.1.1
  refine ⟨base.trans,fun x y p xw yw pair =>
    base.closed .opair x y x xw yw xw p (rd_opair_value_l Z.1 pair),t.index,⟨z,zw⟩,?_,?_,?_,?_,?_⟩
  · intro a aw φ hd hc D read
    exact (t.bind_l Z zw (D := D a) fun _ _ f g => f.bounded_l Z t g aw hd hc D read).table_l Z t h
  · intro R S rg sg
    obtain_dep ⟨_,a⟩ := h.program_l rg
    obtain_dep ⟨_,b⟩ := h.program_l sg
    obtain_dep ⟨i,iw,left,right⟩ := a.align_l Z t b
    obtain_dep ⟨j,ij,jw⟩ := t.omega.1.2 i iw
    exact (left.comp_l Z t right jw ij.predecessor_mem).table_l Z t h
  · intro R S rg sg
    obtain_dep ⟨_,a⟩ := h.program_l rg
    obtain_dep ⟨_,b⟩ := h.program_l sg
    obtain_dep ⟨_,iw,left,right⟩ := a.align_l Z t b
    apply Ra_binary_d.table_l Z t h
    exact t.bind_l Z iw fun _ _ f g =>
      (left.call_l Z t f g).and_l Z t (right.call_l Z t f g)
  · intro R rg
    obtain_dep ⟨_,a⟩ := h.program_l rg
    apply Ra_binary_d.table_l Z t h
    exact t.bind_l Z (a.index_l Z t) fun _ _ f g => (a.call_l Z t f g).neg_l Z t
  · intro R rg
    obtain_dep ⟨_,a⟩ := h.program_l rg
    apply Ra_binary_d.table_l Z t h
    exact t.bind_l Z (a.index_l Z t) fun _ _ f g => a.call_l Z t g f

theoremₛ Ra_finite_tables_d.quantified_l : Rj_quantified_d W d U G := by
  intro R rg
  obtain_dep ⟨_,a⟩ := h.program_l rg
  apply Ra_binary_d.table_l Z t h
  exact t.bind_l Z (a.index_l Z t) fun _ _ f _ => (a.quant_l Z t).subst_l Z t f

omit h in
/-- 宏后继中任意对象的底层成员测试都有某个内部有限等级。 -/
theoremₛ Ra_measured_m.eliminate_l (bd : ∀ A, M.mem A U → M.MemberSubset A d)
    (xy : M.mem x Y) : ∃ n, Ra_dec_d W P n (fun i => M.mem i x) := by
  obtain_dep ⟨G,tab⟩ := ra_finite_tables_l Z W Y P
  have alg := tab.algebra_l Z t
  obtain_dep ⟨R,rg,read⟩ := alg.measured_step_l Z t.ordinal t.tall bd (tab.quantified_l Z t)
    t.omega t.step xy
  obtain_dep ⟨n,test⟩ := tab.program_l rg
  have v := t.var_l Z (test.index_l Z t)
  exact ⟨n,(test.call_l Z t v v).congr_l fun i iw => read i iw i iw⟩

end YesMetaZFC.SetTheory.InnerModel
