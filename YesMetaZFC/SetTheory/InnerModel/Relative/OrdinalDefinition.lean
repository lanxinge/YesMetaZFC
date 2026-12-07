import YesMetaZFC.SetTheory.InnerModel.Relative.RealSeed
import YesMetaZFC.SetTheory.InnerModel.Relative.TransitiveRecognition
import YesMetaZFC.SetTheory.InnerModel.OD.RelativeClosure
import YesMetaZFC.SetTheory.Descriptive.Topology.Space

/-! # 相对 Jensen 层的实际序数定义码 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal Descriptive
universe u
variable {M : Structure.{u}}

private theorem ja_rd_oa_l (z : M.Models ZF) (f : Bool) (B : M.Domain)
    {k : Rd_sym} {x y v t : M.Domain}
    (xx : Oa_d f B x) (yy : Oa_d f B y) (vv : Oa_d f B v) (h : Rd_fun_d k x y v t) : Oa_d f B t := by
  let φ : UnarySchema 3 := { code := closedₛ rd_fun_m k (.bound 1) (.bound 2) (.bound 3) .newest }
  let σ : Env M 3 := ⟨Fin.cases x (Fin.cases y (fun _ => v)),fun _ => x⟩
  exact oa_unique_l z f B φ σ (Fin.cases xx (Fin.cases yy (fun _ => vv))) (fun s => by
    apply (UnarySchema.read_open _ _ σ s).trans
    exact (rd_fun_sat_l z.1 k (σ.push s) (.bound 1) (.bound 2) (.bound 3) .newest).trans
      ⟨fun g => rd_fun_unique_l z.1 g h,fun eq => eq.symm ▸ h⟩)

/-- 两种序数定义对实数种子的传递闭包使用同一个四步归约。 -/
theorem tc_real_oa_l (z : M.Models ZF) (f : Bool) {ω B S : M.Domain} (hw : M.IsOmega ω)
    (reals : ∀ r, M.mem r B → Fn0_d ω ω r) (tc : Tc_d B S)
    (base : ∀ r, M.mem r B → Oa_d f B r) :
    Oa_d f B S ∧ ∀ x, M.mem x S → Oa_d f B x := by
  have hB := oa_parameter_l z f B
  have hs : Oa_d f B S := by
    let φ : UnarySchema 1 := { code := closedₛ tc_m (.bound 1) .newest }
    let σ : Env M 1 := ⟨fun _ => B,fun _ => B⟩
    exact oa_unique_l z f B φ σ (fun _ => hB) (fun x =>
      (tc_sat_l (σ.push x) (.bound 1) .newest).trans
        ⟨fun hx => tc_unique_l z.1 hx tc,fun eq => eq.symm ▸ tc⟩)
  refine ⟨hs,fun x hx => ?_⟩
  have path := (tc_real_reach_l z hw reals tc x).mp hx
  simp only [tc_real_reach_d] at path
  rcases path with rfl | ⟨r,hr,rfl | ⟨p,hp,h⟩⟩
  · exact hB
  · exact base x hr
  · obtain_dep ⟨i,hi,j,hj,ij⟩ := (reals r hr).1 p hp
    have oi := hw.members_areOrdinals (ZF.modelsKP z) i hi
    have oj := hw.members_areOrdinals (ZF.modelsKP z) j hj
    have iB := oa_ordinal_l z f B oi
    have jB := oa_ordinal_l z f B oj
    rcases h with rfl | ⟨s,sp,rfl | ⟨y,ys,eq⟩⟩
    · exact ja_rd_oa_l z f B iB jB iB (k := .opair) (by
        obtain_dep ⟨a,b,ha,hb,ab⟩ := ij
        intro t
        exact (ab t).trans ⟨fun h => h.elim (fun e => Or.inl (e.symm ▸ ha)) (fun e => Or.inr (e.symm ▸ hb)),
          fun h => h.elim (fun ht => Or.inl (ht.eq z.1 ha))
            (fun ht => Or.inr (z.1.eq_of_same_members t b fun x => (ht x).trans (hb x).symm))⟩)
    · obtain_dep ⟨a,b,ha,hb,ab⟩ := ij
      rcases (ab x).mp sp with rfl | rfl
      · exact ja_rd_oa_l z f B iB iB iB (k := .pair) (fun u => (ha u).trans
          ⟨fun h => Or.inl h,fun h => h.elim id id⟩)
      · exact ja_rd_oa_l z f B iB jB iB (k := .pair) hb
    · subst y
      exact ((kpair_union_l M ij x).mp ⟨s,sp,ys⟩).elim (fun e => e.symm ▸ iB) (fun e => e.symm ▸ jB)

theorem tc_real_op_l (z : M.Models ZF) {ω B S : M.Domain} (hw : M.IsOmega ω)
    (reals : ∀ r, M.mem r B → Fn0_d ω ω r) (tc : Tc_d B S) :
    Op_d B S ∧ ∀ x, M.mem x S → Op_d B x :=
  tc_real_oa_l z true hw reals tc (fun _ => op_member_l z)

/-- 在全内部初等递归中，原始运算闭包的可分离定义部分涵盖所有内部有限构造。 -/
theorem ja_oa_l (z : M.Models ZF) (f : Bool) {B S α X : M.Domain} (o : M.IsOrdinal α) (s : Oa_d f B S)
    (base : ∀ x, M.mem x S → Oa_d f B x) (level : Ja_value_d S α X) :
    ∀ x, M.mem x X → Oa_d f B x := by
  let kp := ZF.modelsKP z
  let k := ZF.models_kpi_l z
  have jh {Y Z : M.Domain} (y : Oa_d f B Y) (members : ∀ t, M.mem t Y → Oa_d f B t)
      (step : Jh_step_d Y Z) : ∀ t, M.mem t Z → Oa_d f B t := by
    obtain_dep ⟨U,succ,cl⟩ := step
    let φ : UnarySchema 1 := {
      code := closedₛ[oa_closed_l f _ _ rfl rfl] oa_m f (.bound 1) .newest }
    let σ : Env M 1 := ⟨fun _ => B,fun _ => B⟩
    obtain ⟨D,ds⟩ := ZF.separation_exists_d z φ σ Z
    have read t : M.mem t D ↔ M.mem t Z ∧ Oa_d f B t :=
      (ds t).trans (and_congr_right fun _ => readₛ oa_sat_l z.1 f _ _ _)
    have ⟨closed,sub,min⟩ := rd_closure_spec_l k cl
    have dClosed : Rd_closed_d D := by
      intro f a b c ha hb hc t ft
      obtain ⟨ha,aB⟩ := (read a).mp ha
      obtain ⟨hb,bB⟩ := (read b).mp hb
      obtain ⟨hc,cB⟩ := (read c).mp hc
      exact (read t).mpr ⟨closed f a b c ha hb hc t ft,ja_rd_oa_l z _ B aB bB cB ft⟩
    have start : M.MemberSubset U D := fun t ht => (read t).mpr
      ⟨sub t ht,((succ t).mp ht).elim (members t) (fun e => (z.1.eq_of_same_members t Y e).symm ▸ y)⟩
    exact fun t ht => ((read t).mp (min D dClosed start t ht)).2
  let φ : UnarySchema 2 := {
    code := closedₛ[⟨by decide,ja_value_m_freeClosed _ _ _ rfl rfl rfl,
      ⟨⟨rfl,rfl⟩,oa_closed_l f _ _ rfl rfl⟩⟩] .imp (KP.ord0_m .newest) (.forallE (.imp (ja_value_m (.bound 3) (.bound 1) .newest)
      (Formula.forallMem .newest (oa_m f (.bound 3) .newest)))) }
  let σ : Env M 2 := ⟨Fin.cases B (fun _ => S),fun _ => S⟩
  have sat a : φ.denote σ a ↔ M.IsOrdinal a → ∀ Y, Ja_value_d S a Y → ∀ t, M.mem t Y → Oa_d f B t := by
    simp only [φ,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
      Formula.satisfies_forallMem_iff,ja_value_sat_l,oa_sat_l z.1,KP.ord0_sat_l kp]
    rfl
  apply (sat α).mp ((KPi.models_iff_l.mp k).2 φ σ ?_ α) o X level
  intro a ih
  apply (sat a).mpr
  intro ao Y hY t ht
  rcases (ja_equation_l S k hY t).mp ht with ht | ⟨b,ba,V,hV,W,hW,ht⟩
  · exact base t ht
  · have bo := ao.mem ba
    have h : Oa_d f B V := by
      let ψ : UnarySchema 2 := { code := closedₛ ja_value_m (.bound 1) (.bound 2) .newest }
      let τ : Env M 2 := ⟨Fin.cases S (fun _ => b),fun _ => S⟩
      exact oa_unique_l z f B ψ τ (Fin.cases s (fun _ => oa_ordinal_l z f B bo)) (fun Z => by
        apply (UnarySchema.read_open _ _ τ Z).trans
        exact (ja_value_sat_l (τ.push Z) (.bound 1) (.bound 2) .newest).trans
          ⟨fun v => ja_value_unique_l S k v hV,fun e => e.symm ▸ hV⟩)
    exact jh h ((sat b).mp (ih b ba) bo V hV) hW t ht

theorem ja_op_l (z : M.Models ZF) {B S α X : M.Domain} (o : M.IsOrdinal α) (s : Op_d B S)
    (base : ∀ x, M.mem x S → Op_d B x) (level : Ja_value_d S α X) :
    ∀ x, M.mem x X → Op_d B x := ja_oa_l z true o s base level

/-- 在实际传递评价层内部得到全部对象的定义码，实数空间和传递闭包均取原集合。 -/
theorem ja_rt_op_l (z : M.Models ZF) {ω B S X : M.Domain}
    (hw₀ : M.IsOmega ω)
    (reals : ∀ x, M.mem x X → (M.mem x B ↔ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) x ω ω))
    (tc : Tc_d B S)
    (tr : M.TransitiveSet X) (nx : Nonempty {x // M.mem x X}) (native : (rt_model_l X nx).Models ZF)
    (hw : M.mem ω X) (hB : M.mem B X) (s : (rt_model_l X nx).Domain) (sS : s.val = S)
    (constructible : ∀ x : (rt_model_l X nx).Domain, La_d s x) :
    let N := rt_model_l X nx
    let r : N.Domain := ⟨B,hB⟩
    Baire_d (kp_pair_l (ZF.modelsKP native)) (⟨ω,hw⟩ : N.Domain) r ∧ ∀ x, Op_d r x := by
  let N := rt_model_l X nx
  let w : N.Domain := ⟨ω,hw⟩
  let r : N.Domain := ⟨B,hB⟩
  let K := kp_pair_l (ZF.modelsKP native)
  have sw : Baire_d K w r := by
    refine ⟨rt_omega_l tr nx z.1 w hw₀,fun f => ?_⟩
    let σ : Env N 2 := ⟨Fin.cases f (fun _ => w),fun _ => w⟩
    refine (reals f.val f.property).trans ?_
    exact (rt_function_from_formula_l tr nx z.1 (KP.exists_pair (ZF.modelsKP z))
      σ (.bound 0) (.bound 1) (.bound 1)).symm.trans
        (Formula.satisfies_isFunctionFromTo_iff K native.1 σ (.bound 0) (.bound 1) (.bound 1))
  have nTC : Tc_d r s := by
    refine ⟨fun a ha b hb => show M.mem b.val s.val from sS.symm ▸ tc.1 a.val (sS ▸ ha) b.val hb,
      show M.mem B s.val from sS.symm ▸ tc.2.1,?_⟩
    intro T trT rT y hy
    have t : M.TransitiveSet T.val := fun a ha b hb =>
      trT ⟨a,tr T.val T.property a ha⟩ ha ⟨b,tr a (tr T.val T.property a ha) b hb⟩ hb
    exact tc.2.2 T.val t rT y.val (sS ▸ hy)
  obtain ⟨hs,base⟩ := tc_real_op_l native sw.1
    (fun d hd => fn0_of_function_l (ZF.modelsKP native) ((sw.2 d).mp hd)) nTC
  refine ⟨sw,fun x => ?_⟩
  obtain_dep ⟨a,Y,⟨ao,hY⟩,hx⟩ := constructible x
  exact ja_op_l native ao hs base hY x hx

end YesMetaZFC.SetTheory.InnerModel.Relative
