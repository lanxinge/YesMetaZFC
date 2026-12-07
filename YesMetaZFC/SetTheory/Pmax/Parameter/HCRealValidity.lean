import YesMetaZFC.SetTheory.Pmax.Parameter.HCRealRelation
import YesMetaZFC.SetTheory.Collapse.RelationSequence
import YesMetaZFC.SetTheory.Collapse.RelationIso
import YesMetaZFC.SetTheory.InnerModel.Relative.RealTemplateSyntax

/-! # 有根实数码的模板合法性与内部坍塌 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Descriptive Relative
universe u
variable {M : Structure.{u}}

private noncomputable def kc_agree_m {n} (f g b i j : Term n) : Formula 1 n :=
  kc_all_m f (.iff (kc_edge_m f.weaken g.weaken b.weaken .newest i.weaken)
    (kc_edge_m f.weaken g.weaken b.weaken .newest j.weaken))

private noncomputable def kc_ext_row_m {n} (f g b i j : Term n) : Formula 1 n :=
  .imp (kc_bit_m f g b i i) (.imp (kc_bit_m f g b j j)
    (.imp (kc_agree_m f g b i j) (Formula.extensionalEq i j)))

noncomputable def kc_shape_m {n} (f g b : Term n) : Formula 1 n :=
  .conj (kc_some_m f (.conj (Formula.forallMem .newest .falsum)
    (kc_bit_m f.weaken g.weaken b.weaken .newest .newest)))
    (kc_all_m f (kc_all_m f.weaken (kc_ext_row_m f.weaken.weaken g.weaken.weaken b.weaken.weaken
      (.bound 1) .newest)))

theorem kc_shape_delta_l {n} (f g b : Term n) : (kc_shape_m f g b).IsDelta0 :=
  .conj (kc_some_delta_l (.conj (.forallMem _ .falsum) (kc_bit_delta_l ..)))
    (kc_all_delta_l (kc_all_delta_l (.imp (kc_bit_delta_l ..) (.imp (kc_bit_delta_l ..)
      (.imp (kc_all_delta_l (.iff (kc_edge_delta_l ..) (kc_edge_delta_l ..))) (.atom _ _ _))))))

private theorem kc_agree_sat_l (E : Extensional M) {n} (ρ : Env M n) (f g b i j : Term n)
    {ω : M.Domain} (ff : Fn0_d ω ω (f.eval ρ)) :
    Formula.satisfies ρ (kc_agree_m f g b i j) ↔ ∀ k, M.mem k ω →
      (Kc_edge_d (f.eval ρ) (g.eval ρ) (b.eval ρ) k (i.eval ρ) ↔
        Kc_edge_d (f.eval ρ) (g.eval ρ) (b.eval ρ) k (j.eval ρ)) := by
  rw [kc_agree_m, kc_all_sat_l ρ _ _ ff]
  simp only [Formula.satisfies_iff_iff,kc_edge_sat_l E,Definitional.Term.eval_weaken,Definitional.Term.eval_newest]

private theorem kc_shape_sat_l (E : Extensional M) {n} (ρ : Env M n) (f g b : Term n)
    {ω D R z : M.Domain} (ff : Fn0_d ω ω (f.eval ρ))
    (read : Kc_rel_d (f.eval ρ) (g.eval ρ) (b.eval ρ) D R)
    (sub : M.MemberSubset D ω) (hz : ∀ t, ¬ M.mem t z) (zw : M.mem z ω) :
    Formula.satisfies ρ (kc_shape_m f g b) ↔ M.mem z D ∧ Wc_ext_d D R := by
  have root : (∃ i, M.mem i ω ∧ (∀ t, ¬ M.mem t i) ∧
      Kc_bit_d (f.eval ρ) (g.eval ρ) (b.eval ρ) i i) ↔ M.mem z D := by
    exact ⟨fun ⟨i,_,empty,ii⟩ => (E.eq_of_same_members i z (fun t => iff_of_false (empty t) (hz t))) ▸
      (read.carrier i).mpr ii,fun zd => ⟨z,zw,hz,(read.carrier z).mp zd⟩⟩
  have inω (i : M.Domain) : Fn0_d ω ω (f.weaken.eval (ρ.push i)) := by
    simpa only [Definitional.Term.eval_weaken] using ff
  have inω₂ (i j : M.Domain) : Fn0_d ω ω (f.weaken.weaken.eval ((ρ.push i).push j)) := by
    simpa only [Definitional.Term.eval_weaken] using ff
  simp only [kc_shape_m,Formula.satisfies_conj_iff,kc_some_sat_l ρ _ _ ff,kc_all_sat_l ρ _ _ ff,
    kc_all_sat_l _ _ _ (inω _),kc_ext_row_m,Formula.satisfies_imp_iff,kc_agree_sat_l E _ _ _ _ _ _ (inω₂ _ _),
    Formula.satisfies_extensionalEq_iff_eq E, kc_bit_sat_l E, Formula.satisfies_forallMem_iff,
    Formula.satisfies_falsum_iff,Definitional.Term.eval_newest,Definitional.Term.eval_weaken]
  refine and_congr root ⟨?_,?_⟩
  · intro h i hi j hj agree
    apply h i (sub i hi) j (sub j hj) ((read.carrier i).mp hi) ((read.carrier j).mp hj)
    intro k kw
    by_cases kd : M.mem k D
    · exact (read.edges k i).symm.trans ((agree k kd).trans (read.edges k j))
    · exact iff_of_false (fun h => kd ((read.carrier k).mpr h.1))
        (fun h => kd ((read.carrier k).mpr h.1))
  · intro h i _ j _ ii jj agree
    apply h i ((read.carrier i).mpr ii) j ((read.carrier j).mpr jj)
    intro k kd
    exact (read.edges k i).trans ((agree k (sub k kd)).trans (read.edges k j).symm)

private noncomputable def kc_desc_row_m {n} (f g b c i j x y : Term n) : Formula 1 n :=
  .imp (KP.succ0_m j i) (.imp (rd_entry0_m i x c) (.imp (rd_entry0_m j y c) (kc_edge_m f g b y x)))

/-- 下降检验只量化自然数，下降函数本身由实数量词提供。 -/
noncomputable def kc_desc_m {n} (f g b c : Term n) : Formula 1 n :=
  kc_all_m f (kc_all_m f.weaken (kc_all_m f.weaken.weaken (kc_all_m f.weaken.weaken.weaken
    (kc_desc_row_m f.weaken.weaken.weaken.weaken g.weaken.weaken.weaken.weaken b.weaken.weaken.weaken.weaken
      c.weaken.weaken.weaken.weaken (.bound 3) (.bound 2) (.bound 1) .newest))))

theorem kc_desc_delta_l {n} (f g b c : Term n) : (kc_desc_m f g b c).IsDelta0 :=
  kc_all_delta_l (kc_all_delta_l (kc_all_delta_l (kc_all_delta_l
    (.imp (KP.succ0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (kc_edge_delta_l ..)))))))

private theorem kc_desc_sat_l (E : Extensional M) {n} (ρ : Env M n) (f g b c : Term n)
    {ω D R : M.Domain} (ff : Fn0_d ω ω (f.eval ρ)) (cf : Fn0_d ω ω (c.eval ρ))
    (read : Kc_rel_d (f.eval ρ) (g.eval ρ) (b.eval ρ) D R) :
    Formula.satisfies ρ (kc_desc_m f g b c) ↔ Wf_desc_d R (c.eval ρ) := by
  have f₁ (i : M.Domain) : Fn0_d ω ω (f.weaken.eval (ρ.push i)) := by
    simpa only [Definitional.Term.eval_weaken] using ff
  have f₂ (i j : M.Domain) : Fn0_d ω ω (f.weaken.weaken.eval ((ρ.push i).push j)) := by
    simpa only [Definitional.Term.eval_weaken] using ff
  have f₃ (i j x : M.Domain) : Fn0_d ω ω (f.weaken.weaken.weaken.eval (((ρ.push i).push j).push x)) := by
    simpa only [Definitional.Term.eval_weaken] using ff
  simp only [kc_desc_m,kc_all_sat_l ρ _ _ ff,kc_all_sat_l _ _ _ (f₁ _),kc_all_sat_l _ _ _ (f₂ _ _),
    kc_all_sat_l _ _ _ (f₃ _ _ _),kc_desc_row_m,Formula.satisfies_imp_iff,KP.succ0_sat_l E,
    kc_edge_sat_l E,rd_entry0_sat_l E,Definitional.Term.eval_newest,Definitional.Term.eval_weaken]
  exact ⟨fun h i j x y ij ix jy =>
    (read.edges y x).mpr (h i (cf.bound_l ix).1 j (cf.bound_l jy).1 x (cf.bound_l ix).2
      y (cf.bound_l jy).2 ij ix jy),
    fun h i _ j _ x _ y _ ij ix jy => (read.edges y x).mp (h i j x y ij ix jy)⟩

/-- 真下降自动落在码的载体中，包括只有根的边界情形。 -/
private theorem kc_desc_target_l {ω f g b D R c : M.Domain} (hw : M.IsOmega ω)
    (cf : Fn0_d ω ω c) (read : Kc_rel_d f g b D R) (h : Wf_desc_d R c) : Fn0_d ω D c := by
  apply cf.retarget_l
  intro i x ix
  obtain_dep ⟨j,step,jw⟩ := hw.1.2 i (cf.bound_l ix).1
  obtain_dep ⟨y,_,jy⟩ := cf.2.1 j jw
  exact (read.carrier x).mpr ((read.edges y x).mp (h i j x y step ix jy)).2.1

theorem kc_shape_closed_l {n} (f g b : Term n) (hf : f.freeSupport = [])
    (hg : g.freeSupport = []) (hb : b.freeSupport = []) : (kc_shape_m f g b).FreeClosed := by
  have F : f.weaken.weaken.weaken.freeSupport = [] := by simpa using hf
  have G : g.weaken.weaken.weaken.freeSupport = [] := by simpa using hg
  have B : b.weaken.weaken.weaken.freeSupport = [] := by simpa using hb
  refine ⟨kc_some_closed_l _ _ hf ⟨⟨⟨rfl,rfl⟩,trivial⟩,kc_bit_closed_l _ _ _ _ _ (by simpa using hf)
    (by simpa using hg) (by simpa using hb) rfl rfl⟩,
    kc_all_closed_l _ _ hf (kc_all_closed_l _ _ (by simpa using hf) ?_)⟩
  exact ⟨kc_bit_closed_l _ _ _ _ _ (by simpa using hf) (by simpa using hg) (by simpa using hb) rfl rfl,
    kc_bit_closed_l _ _ _ _ _ (by simpa using hf) (by simpa using hg) (by simpa using hb) rfl rfl,
    kc_all_closed_l _ _ (by simpa using hf)
      ⟨kc_edge_closed_l _ _ _ _ _ F G B rfl rfl,kc_edge_closed_l _ _ _ _ _ F G B rfl rfl⟩,
    Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))⟩

theorem kc_desc_closed_l {n} (f g b c : Term n) (hf : f.freeSupport = [])
    (hg : g.freeSupport = []) (hb : b.freeSupport = []) (hc : c.freeSupport = []) :
    (kc_desc_m f g b c).FreeClosed := by
  refine kc_all_closed_l _ _ hf (kc_all_closed_l _ _ (by simpa using hf)
    (kc_all_closed_l _ _ (by simpa using hf) (kc_all_closed_l _ _ (by simpa using hf) ?_)))
  refine ⟨?_,?_,?_,kc_edge_closed_l _ _ _ _ _ (by simpa using hf) (by simpa using hg) (by simpa using hb) rfl rfl⟩
  · simp -implicitDefEqProofs [KP.succ0_m,Definitional.Formula.FreeClosed]
  all_goals simp -implicitDefEqProofs [rd_entry0_m,kpair0_m,pair0_m,Definitional.Formula.FreeClosed,hc]

/-- 槽依次是配对的两列以及待检实数；新增的实数槽承载可能的下降。 -/
noncomputable def kc_valid_t : Rt_form_m 3 :=
  .conj (.bounded (kc_shape_m (.bound 0) (.bound 1) (.bound 2))
      (kc_shape_closed_l _ _ _ rfl rfl rfl) (kc_shape_delta_l ..))
    (.neg (.existsR (.bounded (kc_desc_m (.bound 1) (.bound 2) (.bound 3) (.bound 0))
      (kc_desc_closed_l _ _ _ _ rfl rfl rfl rfl) (kc_desc_delta_l ..))))

structure Kc_valid_d (z D R : M.Domain) : Prop where
  root : M.mem z D
  ext : Wc_ext_d D R
  wf : Wf_rel_d D R

variable (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

private theorem kc_valid_test_l (E : Extensional M) {ω z A B f g b D R : M.Domain} (hw : M.IsOmega ω)
    (hz : ∀ x, ¬ M.mem x z) (zw : M.mem z ω)
    (Breal : ∀ r, M.mem r B ↔ Fn0_d ω ω r) (ff : Fn0_d ω ω f)
    (sub : M.MemberSubset D ω) (read : Kc_rel_d f g b D R) :
    Rt_truth_d A B kc_valid_t (fun i => [f,g,b].get i) ↔
      M.mem z D ∧ Wc_ext_d D R ∧ ∀ c, Fn0_d ω D c → ¬ Wf_desc_d R c := by
  let v : Fin 3 → M.Domain := fun i => [f,g,b].get i
  let ρ : Env M 3 := ⟨v,fun _ => A⟩
  let ξ (c : M.Domain) : Env M 4 := ⟨Fin.cases c v,fun _ => A⟩
  have shape : Formula.satisfies ρ (kc_shape_m (.bound 0) (.bound 1) (.bound 2)) ↔
      M.mem z D ∧ Wc_ext_d D R :=
    kc_shape_sat_l E ρ (.bound 0) (.bound 1) (.bound 2) ff read sub hz zw
  have desc (c : M.Domain) (cf : Fn0_d ω ω c) :
      Formula.satisfies (ξ c) (kc_desc_m (.bound 1) (.bound 2) (.bound 3) (.bound 0)) ↔ Wf_desc_d R c :=
    kc_desc_sat_l E (ξ c) (.bound 1) (.bound 2) (.bound 3) (.bound 0) ff cf read
  change (Formula.satisfies ρ (kc_shape_m (.bound 0) (.bound 1) (.bound 2)) ∧
    ¬ ∃ c, M.mem c B ∧ Formula.satisfies (ξ c) (kc_desc_m (.bound 1) (.bound 2) (.bound 3) (.bound 0))) ↔ _
  refine (and_congr_left fun _ => shape).trans ?_
  constructor
  · rintro ⟨⟨root,ext⟩,no⟩
    refine ⟨root,ext,fun c cf h => ?_⟩
    have cr := cf.mono_target_l sub
    exact no ⟨c,(Breal c).mpr cr,(desc c cr).mpr h⟩
  · rintro ⟨root,ext,no⟩
    refine ⟨⟨root,ext⟩,?_⟩
    rintro ⟨c,cB,h⟩
    have cr := (Breal c).mp cB
    have d := (desc c cr).mp h
    exact no c (kc_desc_target_l hw cr read d) d

include Z in
/-- 已有实际良基性时，经实数模板验证合法性不需要 DC。 -/
theorem Kc_valid_d.truth_l {ω z A B f g b D R : M.Domain} (hw : M.IsOmega ω)
    (hz : ∀ x, ¬ M.mem x z) (zw : M.mem z ω)
    (Breal : ∀ r, M.mem r B ↔ Fn0_d ω ω r) (ff : Fn0_d ω ω f)
    (sub : M.MemberSubset D ω) (read : Kc_rel_d f g b D R) (h : Kc_valid_d z D R) :
    Rt_truth_d A B kc_valid_t (fun i => [f,g,b].get i) :=
  (kc_valid_test_l Z.1 hw hz zw Breal ff sub read).mpr ⟨h.root,h.ext,fun _ cf => wf_no_desc_l Z hw h.wf cf⟩

/-- 合法性的实数量词与实际内部良基性互推，只在构造下降时用 DC。 -/
theorem kc_valid_truth_l {ω z A B f g b D R : M.Domain} (hw : M.IsOmega ω) (dc : Dc_d I ω)
    (hz : ∀ x, ¬ M.mem x z) (zw : M.mem z ω)
    (Breal : ∀ r, M.mem r B ↔ Fn0_d ω ω r) (ff : Fn0_d ω ω f)
    (sub : M.MemberSubset D ω) (read : Kc_rel_d f g b D R) :
    Rt_truth_d A B kc_valid_t (fun i => [f,g,b].get i) ↔ Kc_valid_d z D R :=
  ⟨fun h => by
    obtain_dep ⟨root,ext,no⟩ := (kc_valid_test_l Z.1 hw hz zw Breal ff sub read).mp h
    exact ⟨root,ext,wf_of_no_desc_l Z dc no⟩,fun h => h.truth_l Z hw hz zw Breal ff sub read⟩

/-- 实数模板接受的每个码都产生实际传递集、同构图和根的值。 -/
theorem kc_collapse_l {ω z A B f g b : M.Domain} (hw : M.IsOmega ω) (dc : Dc_d I ω)
    (hz : ∀ x, ¬ M.mem x z) (zw : M.mem z ω) (Breal : ∀ r, M.mem r B ↔ Fn0_d ω ω r)
    (index : Kc_index_d I ω f g) (real : Fn0_d ω ω b)
    (valid : Rt_truth_d A B kc_valid_t (fun i => [f,g,b].get i)) :
    ∃ D R Y F x, M.MemberSubset D ω ∧ Kc_rel_d f g b D R ∧ Kc_valid_d z D R ∧
      M.TransitiveSet Y ∧ M.IsSetBijectionFromTo I F D Y ∧ Rd_entry_d z x F ∧
      ∀ i j a c, Rd_entry_d i a F → Rd_entry_d j c F → (Kc_edge_d f g b i j ↔ M.mem a c) := by
  obtain_dep ⟨D,R,_,sub,read⟩ := kc_relation_decode_l Z hw index real
  have h := (kc_valid_truth_l Z hw dc hz zw Breal index.fst sub read).mp valid
  obtain_dep ⟨Y,F,trans,_,bij,edges⟩ := wc_iso_l kp (ZF.separates_l Z) h.wf h.ext
  obtain_dep ⟨x,_,root⟩ := bij.1.1.2.2 z h.root
  exact_pack ⟨D,R,Y,F,x,sub,read,h,trans,bij,root,fun i j a c ia jc =>
    (read.edges i j).symm.trans (edges i j a c ia jc)⟩

/-- 校验壳使用同一个形状公式。良基失败时给出实际下降实数，另一侧给出实际坍塌。 -/
theorem kc_collapse_alternative_l {ω z f g b : M.Domain} (hw : M.IsOmega ω) (dc : Dc_d I ω)
    (hz : ∀ x, ¬ M.mem x z) (zw : M.mem z ω)
    (index : Kc_index_d I ω f g) (real : Fn0_d ω ω b)
    (shape : Formula.satisfies (⟨fun i => [f,g,b].get i,fun _ => ω⟩ : Env M 3)
      (kc_shape_m (.bound 0) (.bound 1) (.bound 2))) :
    (∃ c, Fn0_d ω ω c ∧ Formula.satisfies (⟨Fin.cases c (fun i => [f,g,b].get i),fun _ => ω⟩ : Env M 4)
      (kc_desc_m (.bound 1) (.bound 2) (.bound 3) (.bound 0))) ∨
    ∃ D R Y F x, M.MemberSubset D ω ∧ Kc_rel_d f g b D R ∧ M.mem z D ∧
      M.TransitiveSet Y ∧ M.IsSetBijectionFromTo I F D Y ∧ Rd_entry_d z x F ∧
      ∀ i j a c, Rd_entry_d i a F → Rd_entry_d j c F → (Kc_edge_d f g b i j ↔ M.mem a c) := by
  classical
  obtain_dep ⟨D,R,_,sub,read⟩ := kc_relation_decode_l Z hw index real
  let ρ : Env M 3 := ⟨fun i => [f,g,b].get i,fun _ => ω⟩
  have sh : M.mem z D ∧ Wc_ext_d D R :=
    (kc_shape_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2) index.fst read sub hz zw).mp shape
  by_cases wf : Wf_rel_d D R
  · obtain_dep ⟨Y,F,trans,_,bij,edges⟩ := wc_iso_l kp (ZF.separates_l Z) wf sh.2
    obtain_dep ⟨x,_,root⟩ := bij.1.1.2.2 z sh.1
    exact .inr ⟨D,R,Y,F,x,sub,read,sh.1,trans,bij,root,fun i j a c ia jc =>
      (read.edges i j).symm.trans (edges i j a c ia jc)⟩
  · left
    apply Classical.byContradiction
    intro no
    apply wf (wf_of_no_desc_l Z dc fun c cf d => no ?_)
    let ξ : Env M 4 := ⟨Fin.cases c (fun i => [f,g,b].get i),fun _ => ω⟩
    have cr := cf.mono_target_l sub
    exact ⟨c,cr,(kc_desc_sat_l Z.1 ξ (.bound 1) (.bound 2) (.bound 3) (.bound 0) index.fst cr read).mpr d⟩

end YesMetaZFC.SetTheory.Pmax
