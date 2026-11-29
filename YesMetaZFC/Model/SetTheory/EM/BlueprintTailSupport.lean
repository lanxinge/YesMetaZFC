import YesMetaZFC.Model.SetTheory.EM.TailSupport
import YesMetaZFC.Model.SetTheory.EM.BlueprintQuotient
import YesMetaZFC.Model.SetTheory.EM.InitialSegment

/-! # 原蓝图标准项在极限指标前的重新表示 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}}

private theorem bs_split_l {κ c : M.Domain} (ord : M.IsOrdinal c)
    (b : List {x // M.mem x κ}) (inc : b.Pairwise (fun x y => M.mem x.val y.val)) :
    ∃ h t, b = h ++ t ∧ (∀ x ∈ h, M.mem x.val c) ∧ ∀ x ∈ t, ¬ M.mem x.val c := by
  induction b with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons x b ih =>
    obtain ⟨xb,ib⟩ := List.pairwise_cons.mp inc
    by_cases xc : M.mem x.val c
    · obtain ⟨h,t,eq,hc,tc⟩ := ih ib
      refine ⟨x::h,t,congrArg (List.cons x) eq,?_,tc⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact xc
      · exact hc y hy
    · refine ⟨[],x::b,rfl,by simp,?_⟩
      intro y hy yc
      rcases List.mem_cons.mp hy with rfl | hy
      · exact xc yc
      · exact xc (ord.transitive y.val yc x.val (xb y hy))

private theorem bs_order_l (z : M.Models ZF) {κ H e i j x y : M.Domain} (ord : M.IsOrdinal κ)
    (sub : M.MemberSubset H κ)
    (enum : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) e κ H)
    (step : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP z)) e κ)
    (ix : Rd_entry_d i x e) (jy : Rd_entry_d j y e) : M.mem i j ↔ M.mem x y := by
  have iκ := enum.input_mem_of_pairMember ix
  have jκ := enum.input_mem_of_pairMember jy
  refine ⟨fun ij => step.2 _ iκ _ jκ ij _ _ ix jy,?_⟩
  intro xy
  rcases ord.wellOrder.linear.compare i iκ j jκ with eq | lt | gt
  · have same := enum.1.2 j x y (z.1.eq_of_same_members i j eq ▸ ix) jy
    exact (KP.mem_irrefl_d (ZF.modelsKP z) y (same ▸ xy)).elim
  · exact lt
  · exact (KP.mem_irrefl_d (ZF.modelsKP z) y ((ord.mem (sub _ (enum.output_mem_of_pairMember jy))).transitive
      x xy y (step.2 _ jκ _ iκ gt _ _ jy ix))).elim

private def bs_slots_l {r n m : Nat} : Fin (r+n+m) → Fin (n+(r+m+1)) :=
  Fin.addCases (Fin.addCases (fun i => (i.castAdd m).castSucc.natAdd n) (fun i => i.castAdd (r+m+1)))
    (fun i => (i.natAdd r).castSucc.natAdd n)

private theorem bs_slots_read_l {r n m : Nat} (h : Fin r → M.Domain) (a : Fin n → M.Domain)
    (p : Fin m → M.Domain) (u : M.Domain) :
    Fin.addCases a (Pr_values_l h p u) ∘ bs_slots_l = Fin.addCases (Fin.addCases h a) p := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Function.comp_apply,bs_slots_l,Fin.addCases_left,Fin.addCases_right,Pr_values_l,Fin.lastCases_castSucc]
    · simp only [Function.comp_apply,bs_slots_l,Fin.addCases_left,Fin.addCases_right]
  · simp only [Function.comp_apply,bs_slots_l,Fin.addCases_right,Pr_values_l,Fin.lastCases_castSucc]

/-- SH30 的标准项版。任意原蓝图标准项若低于极限指标的不可分辨元，其同一取值
    由原相对层中的一个实际标准项实现，序数支撑全部属于更早的真实初段。 -/
theorem bp_sh30_l (z : M.Models ZF) {ω κ U H e β cβ c X R B u C P T D K L : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ) (lim : M.IsLimitOrdinal β) (hβ : M.mem β κ)
    (src : Smem_d (kp_pair_l (ZF.modelsKP z)) c X R) (tr : M.TransitiveSet X)
    (sub : M.MemberSubset κ X) (base : M.MemberSubset B X)
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP z)) ω c X u C P T D K)
    (measure : Nm_measure_d κ U) (hH : M.mem H U)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP z)) ω c X B u H)
    (enum : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP z)) e κ H)
    (step : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP z)) e κ) (cut : Rd_entry_d β cβ e)
    (early : Bp_initial_d (kp_pair_l (ZF.modelsKP z)) e β L)
    (s : Bp_term_m (kp_pair_l (ZF.modelsKP z)) ω B κ T) (hs : Bp_supported_d (kp_pair_l (ZF.modelsKP z)) H s)
    {x : M.Domain} (below : M.mem x cβ)
    (eval : Wt_eval_d (kp_pair_l (ZF.modelsKP z)) K bp_seed_l (St_realize_m (kp_pair_l (ZF.modelsKP z)) s) x) :
    ∃ t : Bp_term_m (kp_pair_l (ZF.modelsKP z)) ω B κ T,
      Bp_supported_d (kp_pair_l (ZF.modelsKP z)) L t ∧
      Wt_eval_d (kp_pair_l (ZF.modelsKP z)) K bp_seed_l (St_realize_m (kp_pair_l (ZF.modelsKP z)) t) x := by
  let k := ZF.modelsKP z
  let I := kp_pair_l k
  have HK := measure.ultra.1.1 H hH
  obtain ⟨b,r,inc,cover,_,p,_,es,_⟩ := wt_common_parameters_l z.1 ord s s
  obtain ⟨h,t,split,hlt,tlt⟩ := bs_split_l (ord.mem (HK _ (enum.1.1.output_mem_of_pairMember cut))) b inc
  subst b
  have enumAt (v : {a // M.mem a κ}) (hv : v ∈ h ++ t) : ∃ i, M.mem i κ ∧ Rd_entry_d i v.val e :=
    enum.2 v.val (hs v (((cover v).mp hv).elim id id))
  cases t with
  | nil =>
    refine ⟨s,?_,eval⟩
    intro v hv
    have vb := (cover v).mpr (Or.inl hv)
    obtain ⟨i,_,iv⟩ := enumAt v vb
    exact (early v.val).mpr ⟨i,(bs_order_l z ord HK enum.1.1 step iv cut).mpr (hlt v (by simpa using vb)),iv⟩
  | cons v t =>
    let b := v :: t
    obtain ⟨i,hi⟩ := wt_collect_l (fun j : Fin h.length =>
      enumAt (h.get j) (List.mem_append_left _ (List.get_mem h j)))
    obtain ⟨j,hj⟩ := wt_collect_l (fun j : Fin b.length =>
      enumAt (b.get j) (List.mem_append_right _ (List.get_mem b j)))
    have hb := List.pairwise_append.mp inc
    have indexH q := (bs_order_l z ord HK enum.1.1 step (hi q).2 cut).mpr (hlt (h.get q) (List.get_mem h q))
    have indexB q (hq : M.mem (j q) β) : False :=
      tlt (b.get q) (List.get_mem b q) ((bs_order_l z ord HK enum.1.1 step (hj q).2 cut).mp hq)
    have incH (q l : Fin h.length) (ql : q < l) := (bs_order_l z ord HK enum.1.1 step (hi q).2 (hi l).2).mpr
      ((List.pairwise_iff_getElem.mp hb.1) q.val l.val q.isLt l.isLt ql)
    have incB (q l : Fin b.length) (ql : q < l) := (bs_order_l z ord HK enum.1.1 step (hj q).2 (hj l).2).mpr
      ((List.pairwise_iff_getElem.mp hb.2.1) q.val l.val q.isLt l.isLt ql)
    let A := fun l : Fin h.length => (h.get l).val
    let V := fun l : Fin b.length => (b.get l).val
    let Q := fun l : Fin r.length => (r.get l).val
    let l₀ : (h ++ b).length = h.length + b.length := by rw [List.length_append]
    let len : (h ++ b).length + r.length = h.length + b.length + r.length := by rw [List.length_append]
    let f := bs_slots_l ∘ Fin.cast len
    let q := p.subst fun l => .gen (f l)
    have cl (u : Fin (h.length+b.length)) : Fin.cast len.symm (u.castAdd r.length) =
        (Fin.cast l₀.symm u).castAdd r.length := Fin.ext rfl
    have cr (u : Fin r.length) : Fin.cast len.symm (u.natAdd (h.length+b.length)) =
        u.natAdd (h++b).length := Fin.ext (congrArg (fun n => n + u.val) l₀.symm)
    have readOld (l : Fin (h.length+b.length+r.length)) :
        Fin.addCases (Fin.addCases A V) Q l = bp_seed_l (wt_parameter_gen_l (h ++ b) r (Fin.cast len.symm l)) := by
      refine Fin.addCases (fun l => ?_) (fun l => ?_) l
      · refine Fin.addCases (fun l => ?_) (fun l => ?_) l
        · simp only [cl,Fin.addCases_left,A,wt_parameter_gen_l,bp_seed_l,Sum.elim_inr,List.get_eq_getElem]
          exact congrArg Subtype.val (List.getElem_append_left (bs := b) l.isLt).symm
        · simp only [cl,Fin.addCases_left,Fin.addCases_right,V,wt_parameter_gen_l,bp_seed_l,Sum.elim_inr,
            List.get_eq_getElem,Fin.val_cast,Fin.val_natAdd]
          simpa only [Nat.add_sub_cancel_left] using
            congrArg Subtype.val (List.getElem_append_right (as := h) (bs := b) (Nat.le_add_right h.length l.val)).symm
      · simp only [cr,Fin.addCases_right,Q,wt_parameter_gen_l,bp_seed_l,Sum.elim_inl]
    have old : Fin.addCases (Fin.addCases A V) Q ∘ Fin.cast len =
        bp_seed_l ∘ wt_parameter_gen_l (h ++ b) r := by
      funext l
      have cancel : Fin.cast len.symm (Fin.cast len l) = l := Fin.ext rfl
      exact (readOld (Fin.cast len l)).trans (congrArg (bp_seed_l ∘ wt_parameter_gen_l (h ++ b) r) cancel)
    have prev : Wt_eval_d I K bp_seed_l (St_realize_m I (wt_parameters_expand_l (h ++ b) r p)) x := es.symm ▸ eval
    have val := (st_eval_rename_l I z.1 weak.graph.1 (wt_parameter_gen_l (h ++ b) r) bp_seed_l p x).mp prev
    have old' : Fin.addCases V (Pr_values_l A Q u) ∘ f = bp_seed_l ∘ wt_parameter_gen_l (h ++ b) r := by
      rw [show Fin.addCases V (Pr_values_l A Q u) ∘ f =
          (Fin.addCases V (Pr_values_l A Q u) ∘ bs_slots_l) ∘ Fin.cast len from rfl,bs_slots_read_l]
      exact old
    have vq := (st_eval_rename_l I z.1 weak.graph.1 f (Fin.addCases V (Pr_values_l A Q u)) p x).mpr
      (old'.symm ▸ val)
    obtain ⟨a,ae,va⟩ := st_sh30_l z hw ord lim hβ src tr sub base weak measure hH ind enum.1.1 step cut
      i j A V Q indexH incH indexB incB (fun l => (hi l).2) (fun l => (hj l).2) (fun l => (r.get l).property) q below vq
    let a₀ (l : Fin b.length) : {x // M.mem x κ} := ⟨a l,(ae l).elim fun ξ hξ => HK _
      (enum.1.1.output_mem_of_pairMember hξ.2)⟩
    let g₀ : Fin (h.length+b.length+r.length) → {x // M.mem x B} ⊕ {x // M.mem x κ} :=
      Fin.addCases (Fin.addCases (fun l => Sum.inr (h.get l)) (fun l => Sum.inr (a₀ l))) (fun l => Sum.inl (r.get l))
    let g := g₀ ∘ Fin.cast len
    have supported (l : Fin (h.length+b.length+r.length)) (x : {x // M.mem x κ}) :
        g₀ l = .inr x → M.mem x.val L := by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) l
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · simp only [g₀,Fin.addCases_left,Sum.inr.injEq]
          rintro rfl
          exact (early _).mpr ⟨i j,indexH j,(hi j).2⟩
        · simp only [g₀,Fin.addCases_left,Fin.addCases_right,Sum.inr.injEq]
          rintro rfl
          exact (early _).mpr (ae j)
      · simp only [g₀,Fin.addCases_right,reduceCtorEq]
        exact False.elim
    have supports l x := supported (Fin.cast len l) x
    refine ⟨p.subst (fun l => .gen (g l)),p.ord_support_rename_l g (fun x => M.mem x.val L) supports,?_⟩
    apply (st_eval_rename_l I z.1 weak.graph.1 g bp_seed_l p x).mpr
    have new : Fin.addCases a (Pr_values_l A Q u) ∘ f = bp_seed_l ∘ g := by
      rw [show Fin.addCases a (Pr_values_l A Q u) ∘ f =
          (Fin.addCases a (Pr_values_l A Q u) ∘ bs_slots_l) ∘ Fin.cast len from rfl,bs_slots_read_l]
      have readNew (l : Fin (h.length+b.length+r.length)) :
          Fin.addCases (Fin.addCases A a) Q l = bp_seed_l (g₀ l) := by
        refine Fin.addCases (fun j => ?_) (fun j => ?_) l
        · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
          · simp only [g₀,Fin.addCases_left,bp_seed_l,Sum.elim_inr,A]
          · simp only [g₀,Fin.addCases_left,Fin.addCases_right,bp_seed_l,Sum.elim_inr,a₀]
        · simp only [g₀,Fin.addCases_right,bp_seed_l,Sum.elim_inl,Q]
      exact funext fun l => readNew (Fin.cast len l)
    exact new ▸ (st_eval_rename_l I z.1 weak.graph.1 f (Fin.addCases a (Pr_values_l A Q u)) p x).mp va

/-- 在共同的实际取值商中，任何低于分隔点的标准类已属于更早初段的项像。 -/
theorem Bq_image_d.sh30_l (z : M.Models ZF) {ω κ U H e β cβ c X R B u C P T D K L : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ) (lim : M.IsLimitOrdinal β) (hβ : M.mem β κ)
    (src : Smem_d (kp_pair_l (ZF.modelsKP z)) c X R) (tr : M.TransitiveSet X)
    (sub : M.MemberSubset κ X) (base : M.MemberSubset B X)
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP z)) ω c X u C P T D K)
    (measure : Nm_measure_d κ U) (hH : M.mem H U)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP z)) ω c X B u H)
    (enum : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP z)) e κ H)
    (step : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP z)) e κ) (cut : Rd_entry_d β cβ e)
    (early : Bp_initial_d (kp_pair_l (ZF.modelsKP z)) e β L)
    {q : Wt_carrier_l (kp_pair_l (ZF.modelsKP z)) (T := T) K (bp_seed_l (B := B) (κ := κ))}
    (std : Bq_image_d (kp_pair_l (ZF.modelsKP z)) (ω := ω) (L := H) K q)
    {x : M.Domain} (below : M.mem x cβ) (value : Wt_value_d (kp_pair_l (ZF.modelsKP z)) K bp_seed_l q x) :
    Bq_image_d (kp_pair_l (ZF.modelsKP z)) (ω := ω) (L := L) K q := by
  let I := kp_pair_l (ZF.modelsKP z)
  obtain ⟨s,eq⟩ := std
  have old : Wt_eval_d I K bp_seed_l (St_realize_m I s.val) x :=
    (show Wt_value_d I K bp_seed_l (bq_term_class_l I K s) x from eq.symm ▸ value)
  obtain ⟨t,support,v⟩ := bp_sh30_l z hw ord lim hβ src tr sub base weak measure hH ind enum step cut
    early s.val s.property below old
  let t₀ : Bq_term_m I ω B κ T L := ⟨t,support⟩
  exact ⟨t₀,(wt_value_eq_l I z.1 weak.graph.1 bp_seed_l (bq_term_class_l I K t₀) q v value).mpr rfl⟩

end YesMetaZFC.SetTheory.Internal
