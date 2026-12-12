import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureStageCode
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSupportCollapse

/-! # 向下延拓中的单测度层

任一大集的并确定测度序数。沿谓词初等图回收测度序数后，以有界证书反射滤基、
正规性和尾段所需的见证，再把所得单测度层接到第一归约的向下延拓。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal FilterZF
universe u
variable {M : Structure.{u}}

private theorem dj_positive_union_l {D X U V : M.Domain} (h : Dj_stage_d D X U) (hV : M.mem V U) :
    Rd_fun_d .union V V V D := by
  intro i
  constructor
  · intro hi
    obtain_dep ⟨W,wU,tail⟩ := h.tails i hi
    obtain_dep ⟨E,eU,eV,eW⟩ := h.ultra.base.meet V W hV wU
    obtain_dep ⟨x,hx⟩ := h.ultra.proper E eU
    exact ⟨x,eV x hx,tail x (eW x hx)⟩
  · rintro ⟨x,hx,ix⟩
    balance [h.ordinal.transitive, h.ultra.base.bounds]

/-- 延拓图取到目标单测度的临界序数，源谓词以其原像为顶集。 -/
theorem Dj_stage_d.pullback_critical_l (Z : M.Models ZF)
    {D C U c A R Y B b e S j : M.Domain}
    (h : Dj_stage_d D C U) (sc : Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) C U c A R)
    (ob : M.IsOrdinal b) (hy : Ja_value_d B b Y)
    (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) e Y B S)
    (f : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) e S c R j sy.1 sc.2.1) :
    ∃ d, M.IsOrdinal d ∧ Rd_entry_d d D j ∧ M.mem d B ∧ ∀ x, M.mem x B → M.MemberSubset x d := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  let g := f.s0_l I
  have tr := ja_value_trans_l K hy
  have trC : M.TransitiveSet C := h.level.elim fun _ hC => ja_value_trans_l K hC.2
  obtain_dep ⟨y,yY⟩ := sy.1.2.1
  have dA := sc.1.2 D h.index h.ultra.base.top
  let ρ : Env (smdl_structure_l I (R := S) sy.1.2.1) 0 := ⟨Fin.elim0,fun _ => ⟨y,yY⟩⟩
  let η : Env (smdl_structure_l I (R := R) sc.2.1.2.1) 0 := ⟨Fin.elim0,fun _ => ⟨D,h.index⟩⟩
  let φ : Formula 1 1 := .mem .newest .newest
  have read {c X P R} (s : Spred_d I c X P R) (ξ : Env (smdl_structure_l I (R := R) s.1.2.1) 0)
      (x : {z // M.mem z X}) : Formula.satisfies (ξ.push x) φ ↔ M.mem x.val P := by
    simp only [φ,Formula.satisfies_mem_iff]
    exact (spred_read_l I k s x.val x.val).1
  have ex := f.source (.existsE φ) ⟨rfl,rfl⟩ (.existsE (.bounded (.predicate _))) ρ η (fun i => i.elim0)
  rw [Formula.satisfies_exists_iff,Formula.satisfies_exists_iff] at ex
  obtain_dep ⟨V,vB⟩ := ex.mpr ⟨⟨D,h.index⟩,(read sc.2 η _).mpr dA⟩
  obtain_dep ⟨W,_,vw⟩ := f.inject.1.2.2 V.val V.property
  have wU := (sc.1.1 _ ((g.pred_l k sy sc.2 vw).mp ((read sy ρ V).mp vB))).2
  obtain_dep ⟨d,dy,union⟩ := (ja_value_closed_l K ob hy).1.exists_l k .union V.property V.property V.property
  obtain_dep ⟨d',_,dd'⟩ := f.inject.1.2.2 d dy
  have union' := (g.rud_l I k sy sc.2 tr trC .union vw vw vw dd').mp union
  have dd : Rd_entry_d d D j := rd_fun_unique_l k.1 union' (dj_positive_union_l h wU) ▸ dd'
  refine ⟨d,(g.ordinal_l k sy sc.2 tr trC dd).mpr h.ordinal,dd,(g.pred_l k sy sc.2 dd).mpr dA,?_⟩
  intro x hx
  obtain_dep ⟨x',_,xx⟩ := f.inject.1.2.2 x (sy.2.1 x hx)
  exact (g.subset_l I k sy sc.2 tr trC xx dd).mpr
    (h.ultra.base.bounds x' (sc.1.1 _ ((g.pred_l k sy sc.2 xx).mp hx)).2)

/-- 带测度标记的有界见证沿 Σ₁ 图反射。 -/
private theorem dj_marked_exists_l (k : M.Models KP) {X A c R Y B d S j : M.Domain}
    (sx : Spred_d (kp_pair_l k) c X A R) (sy : Spred_d (kp_pair_l k) d Y B S)
    (f : Spred_s1map_d (kp_pair_l k) c R d S j sx.1 sy.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) {n}
    (ψ : Delta0UnarySchema n) (ρ η : Env M n) (rep : ∀ i, Rd_entry_d (ρ.bound i) (η.bound i) j) :
    (∃ x, M.mem x A ∧ ψ.toUnarySchema.denote ρ x) ↔
      ∃ y, M.mem y B ∧ ψ.toUnarySchema.denote η y := by
  let I := kp_pair_l k
  let φ : Formula 1 n := .existsE (.conj (.mem .newest .newest) (pr_base_m ψ.code.erase))
  have read {X A c R} (s : Spred_d I c X A R) (tr : M.TransitiveSet X)
      (ξ : Env (smdl_structure_l I (R := R) s.1.2.1) n) (ζ : Env M n) (eq : ∀ i, (ξ.bound i).val = ζ.bound i) :
      Formula.satisfies ξ φ ↔ ∃ x, M.mem x A ∧ ψ.toUnarySchema.denote ζ x := by
    have matrix (x : {y // M.mem y X}) :
        Formula.satisfies (ξ.push x) (.conj (.mem .newest .newest) (pr_base_m ψ.code.erase)) ↔
        M.mem x.val A ∧ ψ.toUnarySchema.denote ζ x.val := by
      rw [Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,pr_base_sat_l I k s tr _ _ ψ.delta0,
        UnarySchema.denote_iff]
      exact and_congr (spred_read_l I k s x.val x.val).1
        (Formula.closed_env_l _ ψ.code.closed (funext (Fin.cases rfl eq)))
    change Formula.satisfies ξ (.existsE _) ↔ _
    rw [Formula.satisfies_exists_iff]
    exact ⟨fun ⟨x,hx⟩ => ⟨x.val,(matrix x).mp hx⟩,
      fun ⟨x,hx,sat⟩ => ⟨⟨x,s.2.1 x hx⟩,(matrix _).mpr ⟨hx,sat⟩⟩⟩
  obtain_dep ⟨x,xX⟩ := sx.1.2.1
  obtain_dep ⟨y,yY⟩ := sy.1.2.1
  let ρ' : Env (smdl_structure_l I (R := R) sx.1.2.1) n :=
    ⟨fun i => ⟨ρ.bound i,f.inject.1.input_mem_of_pairMember (rep i)⟩,fun _ => ⟨x,xX⟩⟩
  let η' : Env (smdl_structure_l I (R := S) sy.1.2.1) n :=
    ⟨fun i => ⟨η.bound i,f.inject.1.output_mem_of_pairMember (rep i)⟩,fun _ => ⟨y,yY⟩⟩
  have test := f.source φ ⟨⟨rfl,rfl⟩,pr_base_closed_l _ ψ.code.closed⟩
    (.existsE (.bounded (.conj (.predicate _) (.pure ψ.delta0)))) ρ' η' rep
  exact (read sx tx ρ' ρ (fun _ => rfl)).symm.trans (test.trans (read sy ty η' η (fun _ => rfl)))

variable (e : Extensional M) in
private set_predicate Dj_regr_d / dj_regr_m (A T f) in M using e :=
  ⟪∀ i ∈ A, ∀ y ∈ T, rd_entry0_sat_l(i,y,f) → y ∈ i⟫

/-- 回拉正规性只用图的有界矩阵与带标记的常值纤维见证。 -/
private theorem dj_pullback_normal_l (Z : M.Models ZF)
    {D C U c A R Y B b e S j d : M.Domain}
    (h : Dj_stage_d D C U) (sc : Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) C U c A R)
    (hy : Ja_value_d B b Y)
    (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) e Y B S)
    (f : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) e S c R j sy.1 sc.2.1)
    (dd : Rd_entry_d d D j) : Dj_press_down_d Y d B := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  let g := f.s0_l I
  obtain_dep ⟨α,oa,hC⟩ := h.level
  have tc := ja_value_trans_l K hC
  have ty := ja_value_trans_l K hy
  have cc := (ja_value_closed_l K oa hC).1
  intro V F vB fY fn reg
  obtain_dep ⟨T,tY,tT,fT⟩ := ja_transitive_enclosure_l Z hy fY
  have hfn := fn.retarget_l (fun i y iy => (rd_entry_transitive_l tT fT iy).2)
  obtain_dep ⟨V',_,vv⟩ := f.inject.1.2.2 V (sy.2.1 V vB)
  obtain_dep ⟨F',f'C,ff⟩ := f.inject.1.2.2 F fY
  obtain_dep ⟨T',t'C,tt⟩ := f.inject.1.2.2 T tY
  have vU := (sc.1.1 _ ((g.pred_l k sy sc.2 vv).mp vB)).2
  let ξ (d T F V : M.Domain) : Env M 4 := ⟨fun i => [d,T,F,V].get i,fun _ => d⟩
  let φ : Formula 1 4 := .conj (fn0_m (.bound 0) (.bound 1) (.bound 2))
    (dj_regr_m (.bound 3) (.bound 1) (.bound 2))
  have read d T F V : Formula.satisfies (ξ d T F V) φ ↔ Fn0_d d T F ∧ Dj_regr_d V T F := by
    simp only [φ,Formula.satisfies_conj_iff,fn0_sat_l k.1,dj_regr_sat_l k.1]
    rfl
  have test := g.base_l I k sy sc.2 ty tc (p := φ)
    (.conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.mem ..)))))
    ⟨fn0_m_freeClosed _ _ _ rfl rfl rfl,dj_regr_m_freeClosed _ _ _ rfl rfl rfl⟩
    (ξ d T F V) (ξ D T' F' V') (Fin.cases dd (Fin.cases tt (Fin.cases ff (Fin.cases vv (fun i => i.elim0)))))
  have ⟨fn',reg'⟩ := (read D T' F' V').mp (test.mp ((read d T F V).mpr ⟨hfn,fun i hi y _ iy => reg i y hi iy⟩))
  obtain_dep ⟨y,E,yd,eU,es⟩ := h.normal V' F' vU f'C (fn'.mono_target_l (tc T' t'C))
    (fun i v hi iv => reg' i hi v (fn'.bound_l iv).2 iv)
  have yC := tc D h.index y yd
  obtain_dep ⟨W,wC,hw⟩ := cc.exists_l k .fiber f'C yC f'C
  have wU := h.ultra.upward E W eU wC (fun i hi => (fn'.bound_l ((hw i).mp hi)).1)
    (fun i hi => (hw i).mpr (es i hi))
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (Formula.forallMem (.bound 1) (rd_entry0_m .newest (.bound 1) (.bound 4)))
    delta0 := deltaₛ .existsMem _ (.forallMem _ (rd_entry0_delta_l ..)) }
  let ζ (d F : M.Domain) : Env M 2 := ⟨Fin.cases d (fun _ => F),fun _ => d⟩
  have witness d F W : ψ.toUnarySchema.denote (ζ d F) W ↔
      ∃ y, M.mem y d ∧ ∀ i, M.mem i W → Rd_entry_d i y F := by
    simp only [ψ,schema_read,Formula.satisfies_existsMem_iff,Formula.satisfies_forallMem_iff,rd_entry0_sat_l k.1]
    rfl
  obtain_dep ⟨E,eB,hs⟩ := (dj_marked_exists_l k sy sc.2 f ty tc ψ (ζ d F) (ζ D F')
    (Fin.cases dd (fun _ => ff))).mpr ⟨W,sc.1.2 W wC wU,(witness D F' W).mpr ⟨y,yd,fun i => (hw i).mp⟩⟩
  obtain_dep ⟨z,zd,hz⟩ := (witness d F E).mp hs
  exact ⟨z,E,zd,eB,hz⟩

/-- 单测度的滤基、正规性和尾段沿实际 Σ₁ 延拓回到同一个 Jensen 层。 -/
theorem Dj_stage_d.pullback_l (Z : M.Models ZF)
    {D C U c A R Y B b e S j : M.Domain}
    (h : Dj_stage_d D C U) (sc : Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) C U c A R)
    (ob : M.IsOrdinal b) (hy : Ja_value_d B b Y)
    (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) e Y B S)
    (f : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) e S c R j sy.1 sc.2.1) :
    ∃ d, Dj_stage_d d Y B ∧ Rd_entry_d d D j := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  let g := f.s0_l I
  obtain_dep ⟨a,oa,hC⟩ := h.level
  have tc := ja_value_trans_l K hC
  have ty := ja_value_trans_l K hy
  obtain_dep ⟨d,od,dd,top,bounds⟩ := h.pullback_critical_l Z sc ob hy sy f
  have mark {x y} (xy : Rd_entry_d x y j) : M.mem x B ↔ M.mem y U :=
    (g.pred_l k sy sc.2 xy).trans ((ra_cut_iff_l.mp sc.1 y).trans (and_iff_right (f.inject.1.output_mem_of_pairMember xy)))
  let η (x : M.Domain) : Env M 1 := ⟨fun _ => x,fun _ => x⟩
  let σ (x y : M.Domain) : Env M 2 := ⟨Fin.cases x (fun _ => y),fun _ => x⟩
  have meet V W (vB : M.mem V B) (wB : M.mem W B) :
      ∃ E, M.mem E B ∧ M.MemberSubset E V ∧ M.MemberSubset E W := by
    obtain_dep ⟨V',v'C,vv⟩ := f.inject.1.2.2 V (sy.2.1 V vB)
    obtain_dep ⟨W',w'C,ww⟩ := f.inject.1.2.2 W (sy.2.1 W wB)
    have vU := (mark vv).mp vB
    have wU := (mark ww).mp wB
    let χ : Delta0UnarySchema 1 := {code := closedₛ .mem .newest (.bound 1),delta0 := deltaₛ .mem ..}
    obtain_dep ⟨F,fC,hF⟩ := ja_separation_l Z oa hC v'C χ (η W') (fun _ => w'C)
    have spec x : M.mem x F ↔ M.mem x V' ∧ M.mem x W' := by
      have r := hF x
      simp only [χ,schema_read,Formula.satisfies_mem_iff] at r
      exact r
    obtain_dep ⟨L,lU,lv,lw⟩ := h.ultra.base.meet V' W' vU wU
    have fU := h.ultra.upward L F lU fC (fun x hx => h.ultra.base.bounds V' vU x ((spec x).mp hx).1)
      (fun x hx => (spec x).mpr ⟨lv x hx,lw x hx⟩)
    let ψ : Delta0UnarySchema 2 := {
      code := closedₛ .conj (Formula.subset .newest (.bound 1)) (Formula.subset .newest (.bound 2))
      delta0 := deltaₛ .conj (.atom ..) (.atom ..) }
    have read E V W : ψ.toUnarySchema.denote (σ V W) E ↔ M.MemberSubset E V ∧ M.MemberSubset E W := by
      simp only [ψ,schema_read,Formula.satisfies_conj_iff,Formula.satisfies_subset_iff]
      rfl
    obtain_dep ⟨E,eB,he⟩ := (dj_marked_exists_l k sy sc.2 f ty tc ψ (σ V W) (σ V' W')
      (Fin.cases vv (fun _ => ww))).mpr
      ⟨F,sc.1.2 F fC fU,(read F V' W').mpr ⟨fun x hx => ((spec x).mp hx).1,fun x hx => ((spec x).mp hx).2⟩⟩
    exact ⟨E,eB,(read E V W).mp he⟩
  have proper V (vB : M.mem V B) : ∃ x, M.mem x V := by
    obtain_dep ⟨V',_,vv⟩ := f.inject.1.2.2 V (sy.2.1 V vB)
    let φ := Formula.existsMem (.newest : Term 1) (Formula.extensionalEq .newest .newest)
    have read V : Formula.satisfies (η V) φ ↔ ∃ x, M.mem x V := by
      simp only [φ,Formula.satisfies_existsMem_iff,Formula.satisfies_extensionalEq_iff_eq Z.1,and_true]
      rfl
    have test := g.base_l I k sy sc.2 ty tc (p := φ) (.existsMem _ (.atom ..))
      ⟨⟨rfl,rfl⟩,(Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩⟩ (η V) (η V') (fun _ => vv)
    exact (read V).mp (test.mpr ((read V').mpr (h.ultra.proper V' ((mark vv).mp vB))))
  have up V W (vB : M.mem V B) (wY : M.mem W Y) (wd : M.MemberSubset W d) (vw : M.MemberSubset V W) :
      M.mem W B := by
    obtain_dep ⟨V',_,vv⟩ := f.inject.1.2.2 V (sy.2.1 V vB)
    obtain_dep ⟨W',w'C,ww⟩ := f.inject.1.2.2 W wY
    exact (mark ww).mpr (h.ultra.upward V' W' ((mark vv).mp vB) w'C
      ((g.subset_l I k sy sc.2 ty tc ww dd).mp wd) ((g.subset_l I k sy sc.2 ty tc vv ww).mp vw))
  have decide V W (vY : M.mem V Y) (vd : M.MemberSubset V d) (wY : M.mem W Y)
      (diff : Rd_fun_d .diff d V d W) : M.mem V B ∨ M.mem W B := by
    obtain_dep ⟨V',v'C,vv⟩ := f.inject.1.2.2 V vY
    obtain_dep ⟨W',w'C,ww⟩ := f.inject.1.2.2 W wY
    exact (h.ultra.decides V' W' v'C ((g.subset_l I k sy sc.2 ty tc vv dd).mp vd) w'C
      ((g.rud_l I k sy sc.2 ty tc .diff dd vv dd ww).mp diff)).imp (mark vv).mpr (mark ww).mpr
  have tails x (xd : M.mem x d) : ∃ V, M.mem V B ∧ ∀ i, M.mem i V → M.mem x i := by
    have xY := ty d (f.inject.1.input_mem_of_pairMember dd) x xd
    obtain_dep ⟨x',x'C,xx⟩ := f.inject.1.2.2 x xY
    obtain_dep ⟨V,vU,hV⟩ := h.tails x' ((g.mem_l k sy sc.2 xx dd).mp xd)
    let χ : Delta0UnarySchema 1 := {code := closedₛ .mem (.bound 1) .newest,delta0 := deltaₛ .mem ..}
    obtain_dep ⟨W,wC,hW⟩ := ja_separation_l Z oa hC h.index χ (η x') (fun _ => x'C)
    have spec i : M.mem i W ↔ M.mem i D ∧ M.mem x' i := by
      have r := hW i
      simp only [χ,schema_read,Formula.satisfies_mem_iff] at r
      exact r
    have wU := h.ultra.upward V W vU wC (fun i hi => ((spec i).mp hi).1)
      (fun i hi => (spec i).mpr ⟨h.ultra.base.bounds V vU i hi,hV i hi⟩)
    let ψ : Delta0UnarySchema 1 := {
      code := closedₛ Formula.forallMem .newest (.mem (.bound 2) .newest)
      delta0 := deltaₛ .forallMem _ (.mem ..) }
    have read x V : ψ.toUnarySchema.denote (η x) V ↔ ∀ i, M.mem i V → M.mem x i := by
      simp only [ψ,schema_read,Formula.satisfies_forallMem_iff,Formula.satisfies_mem_iff]
      rfl
    obtain_dep ⟨E,eB,he⟩ := (dj_marked_exists_l k sy sc.2 f ty tc ψ (η x) (η x') (fun _ => xx)).mpr
      ⟨W,sc.1.2 W wC wU,(read x' W).mpr (fun i hi => ((spec i).mp hi).2)⟩
    exact ⟨E,eB,(read x E).mp he⟩
  exact ⟨d,⟨⟨b,ob,hy⟩,od,f.inject.1.input_mem_of_pairMember dd,⟨⟨bounds,top,meet⟩,proper,up,decide⟩,
    dj_pullback_normal_l Z h sc hy sy f dd,tails⟩,dd⟩

/-- 单测度阶段的第一归约向下延拓为实际单测度层，并恢复原归约及其嵌入。 -/
theorem Dj_stage_d.downward_extension_l (Z : M.Models ZF)
    {ω D U A α c C R ρ p β B Q d S A₀ β₀ B₀ Q₀ ρ₀ c₀ R₀ e₀ S₀ j : M.Domain}
    (hw : M.IsOmega ω) (stage : Dj_stage_d D C U) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (sc : Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) C U c A R)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ) (pC : M.mem p C)
    (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S)
    (ob₀ : M.IsOrdinal β₀) (h₀ : Ja_value_d A₀ β₀ B₀) (ht₀ : Ra_height_d ρ₀ B₀) (lim₀ : M.IsLimitOrdinal ρ₀)
    (s₀ : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ B₀ Q₀ R₀)
    (f : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c₀ R₀ d S j s₀.1 h.model.1)
    (a₀ : Spred_d (kp_pair_l (ZF.modelsKP Z)) e₀ B₀ A₀ S₀)
    (base : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) e₀ S₀ c R j a₀.1 sc.2.1)
    (amen : Ra_column_amen_d B₀ Q₀ ρ₀) :
    let k := ZF.modelsKP Z
    ∃ D' Y A' e R' g b u, Dj_stage_d D' Y A' ∧ M.IsOrdinal b ∧ Ja_value_d A' b Y ∧ M.MemberSubset b α ∧
      ∃ s' : Spred_d (kp_pair_l k) e Y A' R', Spred_s1map_d (kp_pair_l k) e R' c R g s'.1 sc.2.1 ∧
        Rd_entry_d D' D g ∧ Rd_entry_d u p g ∧ Ra_pr1_d k ω e Y ρ₀ ∧ Ra_r1_gen_d k ω e Y ρ₀ u ∧
        Ra_r1_d k ω A' b e Y ρ₀ u β₀ B₀ Q₀ c₀ R₀ ∧
        (∀ x, M.mem x B₀ → ∀ y, Rd_entry_d x y g ↔ Rd_entry_d x y j) ∧ Ra_cut_d A' B₀ A₀ := by
  have low x (hx : M.mem x ρ) := h.initial x ((h.height x).mp hx).1
  obtain_dep ⟨T,γ,L,H,seed,og,hL,hull⟩ := ra_sw_projectum_hull_l Z oa hw hC low pC
  obtain_dep ⟨Y,A',e,R',g,b,u,ob,hY,ba,s',hg,up,proj,_,gen,_,red,restrict,cut⟩ :=
    h.pullback_projectum_l Z hw oa hC sc.2 hρ og hL seed hull ob₀ h₀ ht₀ lim₀ s₀ f a₀ base amen
  obtain_dep ⟨D',new,dd⟩ := stage.pullback_l Z sc ob hY s' hg
  exact ⟨D',Y,A',e,R',g,b,u,new,ob,hY,ba,s',hg,dd,up,proj,gen,red,restrict,cut⟩

end YesMetaZFC.SetTheory.InnerModel
