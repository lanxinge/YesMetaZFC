import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStandardParameter
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaQuery
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordRelative
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptability
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstReduct

/-! # 第一投影的层内基数性

通过已有的局部真值证书，把内部 Σ₁ 子集沿层内函数取像，得到另一个实际
内部 Σ₁ 式。若函数单射到投影以下，分离所得的小像就能在原层还原缺失子集。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private noncomputable def pr_swi_body_m : Formula 1 11 :=
  .conj (pr_swc_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest (.bound 6) (.bound 7) (.bound 8) (.bound 9))
    (pr_base_m (rd_entry0_m (.bound 4) (.bound 5) (.bound 10)))

private noncomputable def pr_swi_m : Formula 1 6 := rt_exists_m 5 pr_swi_body_m

private theoremₛ pr_swi_closed_l : pr_swi_m.FreeClosed :=
  (rt_exists_closed_l _).mpr ⟨pr_swc_m_freeClosed _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    pr_base_closed_l _ (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl)⟩

private theoremₛ pr_swi_sigma1_l : Pr_sigma1_d pr_swi_m :=
  .existsE <| .existsE <| .existsE <| .existsE <| .existsE <|
    .bounded (.conj (pr_swc_delta_l ..) (.pure (rd_entry0_delta_l ..)))

private theoremₛ pr_swi_read_l (Z : M.Models ZF) {ω A B α c C R n F r}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C B R) (same : ∀ y, M.mem y C → (M.mem y A ↔ M.mem y B))
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) 6)
    (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω (ρ.bound 2).val n F r) (hi : M.mem (ρ.bound 3).val ω) :
    Formula.satisfies ρ pr_swi_m ↔ ∃ x : {y // M.mem y C}, Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c C
      (ρ.bound 1).val (ρ.bound 2).val (ρ.bound 3).val (ρ.bound 4).val x.val ∧ Rd_entry_d x.val (ρ.bound 0).val (ρ.bound 5).val := by
  let k := ZF.modelsKP Z
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) hC
  let u := ρ.bound 1
  let a := ρ.bound 2
  let i := ρ.bound 3
  let s := ρ.bound 4
  let y := ρ.bound 0
  let f := ρ.bound 5
  have arrow {d} (η : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) d) (x y f : Term d) :
      Formula.satisfies η (pr_base_m (rd_entry0_m x y f)) ↔ Rd_entry_d (x.eval η).val (y.eval η).val (f.eval η).val := by
    rw [pr_base_sat_l _ k hs tr _ _ (rd_entry0_delta_l ..)]
    simpa only [pr_eval_l] using (rd_entry0_sat_l k.1 (pr_env_l _ (hs := hs) η) x y f)
  have read : Formula.satisfies ρ pr_swi_m ↔ ∃ x U D S W : {v // M.mem v C},
      (Ra_cut_d B U.val D.val ∧ Ra_swc_d k x.val U.val D.val S.val W.val u.val a.val i.val s.val) ∧
        Rd_entry_d x.val y.val f.val := by
    simp only [pr_swi_m, rt_exists_m, pr_swi_body_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      pr_swc_sat_l k hs tr, arrow]
    rfl
  have check (x : {v // M.mem v C}) := ja_s1_witness_cert_l Z hw oa hC hs same ha a.property u.property hi x.property (s := s.val)
  rw [read]
  constructor
  · rintro ⟨x, U, D, S, W, cert, h⟩
    exact ⟨x, (check x).mpr ⟨U, D, S, W, cert⟩, h⟩
  · rintro ⟨x, truth, pair⟩
    balance via [check]

/-- 沿层内单射把任意域上的 Σ₁ 截面压到投影以下。保留解码式，
使得像一旦落到更早的层，原表也能在那里复原。 -/
theoremₛ Ra_pr1_d.image_separation_l (Z) {ω A B α c C R ρ κ f X D}
    (hw oa hC hs same)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ) (lt : M.mem κ ρ)
    (low : M.MemberSubset κ C) (fC : M.mem f C)
    (hf : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X κ)
    (defD : Ra_s1_subset_d (kp_pair_l (ZF.modelsKP Z)) ω c C X D) :
    ∃ E, M.mem E C ∧ M.MemberSubset E κ ∧
      ∀ x, M.mem x D ↔ ∃ y, M.mem y E ∧ Rd_entry_d x y f := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  have tr := ja_value_trans_l K hC
  obtain_dep ⟨a,n,F,r,b,s,u,i,ha,bw,fn,uC,iw,spec⟩ := defD
  have aC := ja_sformula_mem_l Z hw oa hC uC ha.1
  have sC := rd_finite_seq_mem_l Z hw (ja_value_closed_l K oa hC).1 uC bw fn
  obtain_dep ⟨w, hw', nat⟩ := KPi.exists_omega_l K
  have iC := ja_natural_mem_l Z hC uC ((nat i).mp ((hw'.eq_l Z.1 hw).symm ▸ iw))
  let p : {y // M.mem y C} := ⟨u, uC⟩
  let ρ₀ : Env (smdl_structure_l I (R := R) hs.1.2.1) 5 := ⟨fun j =>
    [p, ⟨a, aC⟩, ⟨i, iC⟩, ⟨s, sC⟩, ⟨f, fC⟩].get j, fun _ => p⟩
  obtain_dep ⟨a', n', F', r', i', b', s', ha', iw', bw', fn', read⟩ :=
    pr_s1_query_l Z hw hs tr (fun _ h => h) uC pr_swi_sigma1_l pr_swi_closed_l ρ₀ (fun j => (ρ₀.bound j).property)
  obtain_dep ⟨E, eC, es⟩ := hρ.separation_l Z lt ha' bw' fn' uC iw'
  have image y : M.mem y E ↔ M.mem y κ ∧ ∃ x, M.mem x D ∧ Rd_entry_d x y f := by
    refine (es y).trans (and_congr_right fun hy => ?_)
    let z : {y // M.mem y C} := ⟨y, low y hy⟩
    have sat : Formula.satisfies (ρ₀.push z) pr_swi_m ↔ ∃ x : {v // M.mem v C},
        Ssk_wit_d I ω c C u a i s x.val ∧ Rd_entry_d x.val y f :=
      pr_swi_read_l Z hw oa hC hs same (ρ₀.push z) ha iw
    refine ((read z).trans sat).trans ⟨?_, ?_⟩
    · rintro ⟨x, q, h⟩
      exact ⟨x.val, (spec _).mpr ⟨hf.1.input_mem_of_pairMember h, q⟩, h⟩
    · rintro ⟨x, dx, h⟩
      have q := (spec x).mp dx
      exact ⟨⟨x, (rd_entry_transitive_l tr fC h).1⟩, q.2, h⟩
  refine ⟨E,eC,fun y hy => ((image y).mp hy).1,fun x => ⟨?_,?_⟩⟩
  · intro dx
    obtain_dep ⟨y,yκ,xy⟩ := hf.1.2.2 x ((spec x).mp dx).1
    exact ⟨y,(image y).mpr ⟨yκ,x,dx,xy⟩,xy⟩
  · rintro ⟨y,ye,xy⟩
    obtain_dep ⟨_,z,zd,zy⟩ := (image y).mp ye
    exact (hf.2 x z y xy zy).symm ▸ zd

/-- 只用图和像所在的层作有界分离，函数的定义域无需另外给出。 -/
theoremₛ ja_preimage_mem_l (Z) {A α C f E D} (oa hC fC) (eC : M.mem E C)
    (dec : ∀ x, M.mem x D ↔ ∃ y, M.mem y E ∧ Rd_entry_d x y f) : M.mem D C := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨T, tC, tt, ft⟩ := ja_transitive_enclosure_l Z hC fC
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ (Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3)))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let η : Env M 2 := ⟨Fin.cases E (fun _ => f), fun _ => f⟩
  have cut x : ψ.toUnarySchema.denote η x ↔ ∃ y, M.mem y E ∧ Rd_entry_d x y f := by
    simp only [ψ, schema_read, Formula.satisfies_existsMem_iff, rd_entry0_sat_l k.1]
    rfl
  obtain_dep ⟨U, hU, us⟩ := ja_separation_l Z oa hC tC ψ η (Fin.cases eC (fun _ => fC))
  have eq : U = D := by
    apply Z.1.eq_of_same_members
    intro x
    rw [us x,cut x,dec x]
    exact and_iff_right_of_imp fun ⟨_,_,xy⟩ => (rd_entry_transitive_l tt ft xy).1
  exact eq ▸ hU

/-- 第一投影无法在原层内单射到任何严格较小的序数。 -/
theoremₛ Ra_pr1_d.no_small_injection_l (Z) {ω A B α c C R ρ κ f}
    (hw oa hC hs same)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ) (lt : M.mem κ ρ) (fC : M.mem f C) :
    ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ρ κ := by
  let K := ZF.models_kpi_l Z
  intro hf
  have tr := ja_value_trans_l K hC
  have sub : M.MemberSubset ρ C := fun x hx => (hf.1.2.2 x hx).elim fun y q => (rd_entry_transitive_l tr fC q.2).1
  obtain_dep ⟨D,no,defD⟩ := hρ.2.1
  obtain_dep ⟨E,eC,_,dec⟩ := hρ.image_separation_l Z hw oa hC hs same lt
    (fun y hy => sub y (hρ.1.transitive κ lt y hy)) fC hf defD
  exact no (ja_preimage_mem_l Z oa hC fC eC dec)

/-- 可接受性把投影以下的序数子集从原层降到第一归约的载体。 -/
theoremₛ Ra_r1_d.small_subset_mem_l (Z) {ω A α c C R ρ p β B Q d S ξ D}
    (hw oa hC)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hρ) (acc : Ra_acceptable_d (ZF.modelsKP Z) A α)
    (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S)
    (lt : M.mem ξ ρ) (dC : M.mem D C) (sub : M.MemberSubset D ξ) : M.mem D B := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  rcases KP.ordinal_trichotomy_l k h.index.1 oa with e | ba | ab
  · have eq := ja_value_unique_l K (e ▸ h.level) hC
    exact eq.symm ▸ dC
  · obtain_dep ⟨δ, dc, ord⟩ := ja_ordinal_part_l Z oa hC (ja_value_mem_l K ba h.level hC)
    have eq := Z.1.eq_of_same_members δ ρ (fun x => (ord x).trans (h.height x).symm)
    exact ra_acceptable_initial_subset_l Z oa hC acc ba h.level (hρ.1.mem lt) ((h.height ξ).mp lt).1
      (eq ▸ dc) (fun x hx => ((h.height x).mp hx).1)
      (fun f fc => hρ.no_small_injection_l Z hw oa hC hs (fun _ _ => Iff.rfl) lt fc) dC sub
  · exact (KP.mem_irrefl_d k α (h.index.2.1 α ab)).elim

/-- 主码的任一合法列在严格小于投影的截面上可在低层取迹。 -/
theoremₛ Ra_r1_d.section_trace_l (Z)
    {ω A α c C R ρ p β B Q d S ξ W T t j s m z i a n F r}
    (hw oa hC)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hρ acc h) (pC : M.mem p C)
    (lt) (mw : M.mem m ω)
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s m ρ)
    (iw : M.mem i ω) (idx : Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) z i j)
    (num : Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω a z)
    (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r) (kt : KPair_d M t j s)
    (sg : ∀ y, M.mem y T ↔ y = t)
    (box : Rd_fun_d .prod ξ T ξ W) :
    ∃ V, M.mem V B ∧ Ra_cut_d Q W V := by
  let k := ZF.modelsKP Z
  let cl := (ja_value_closed_l (ZF.models_kpi_l Z) h.index.1 h.level).1
  have low x (hx : M.mem x ρ) := ((h.height x).mp hx).1
  have ξB := low ξ lt
  have jB := low j (ja_pr1_omega_l Z hw oa hC hρ j (oc_pair_natural_l _ Z hw (sc_num_natural_l _ Z hw num) iw idx))
  have sB := rd_finite_seq_mem_l Z hw cl ξB mw (fn.mono_target_l _ low)
  have tB := cl .opair j s j jB sB jB t (rd_opair_value_l Z.1 kt)
  obtain_dep ⟨T',t'B,pair⟩ := cl.exists_l k .pair tB tB tB
  have eq := Z.1.eq_of_same_members T' T (fun y => (pair y).trans (or_self_iff.trans (sg y).symm))
  have tB : M.mem T B := eq ▸ t'B
  obtain_dep ⟨D,dC,read⟩ := hρ.separation_l Z lt ha mw (fn.mono_target_l _ (fun y hy => h.initial y (low y hy))) pC iw
  have dB := h.small_subset_mem_l Z hw oa hC hs hρ acc lt dC (fun x hx => ((read x).mp hx).1)
  obtain_dep ⟨V,vB,prod⟩ := cl.exists_l k .prod dB tB dB
  have query x := h.code.section_l Z hw kt mw fn iw idx num ha (x := x)
  refine ⟨V,vB,ra_cut_iff_l.mpr fun q => (prod q).trans ⟨?_,?_⟩⟩
  · rintro ⟨x,y,xd,yt,tag⟩
    have ⟨xξ,truth⟩ := (read x).mp xd
    obtain_dep ⟨q',tag',yes⟩ := (query x).mpr ⟨hρ.1.transitive ξ lt x xξ,truth⟩
    have eq := kpair_unique_l M Z.1 tag' ((sg y).mp yt ▸ tag)
    exact ⟨(box q).mpr ⟨x,y,xξ,yt,tag⟩,eq ▸ yes⟩
  · rintro ⟨qw,yes⟩
    obtain_dep ⟨x,y,xξ,yt,tag⟩ := (box q).mp qw
    have truth := ((query x).mp ⟨q,(sg y).mp yt ▸ tag,yes⟩).2
    exact ⟨x,y,(read x).mpr ⟨xξ,truth⟩,yt,tag⟩

/-- 可接受原层的第一主码在每个投影以下的列截面上都有层内迹。 -/
theoremₛ Ra_r1_d.column_amen_l (Z) {ω A α c C R ρ p β B Q d S}
    (hw oa hC)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hρ acc h pC) :
    Ra_column_amen_d B Q ρ := by
  classical
  intro ξ lt t _ U W pair prod V cut
  let k := ZF.modelsKP Z
  have sg y : M.mem y U ↔ y = t := (pair y).trans or_self_iff
  by_cases ne : ∃ q, M.mem q V
  · obtain_dep ⟨q,qV⟩ := ne
    have ⟨qW,qQ⟩ := (ra_cut_iff_l.mp cut q).mp qV
    obtain_dep ⟨x,y,hx,hy,tag⟩ := (prod q).mp qW
    obtain_dep ⟨x',t',j,s,tag',key,xr,⟨m,mw,fn⟩,z,i,a,n,F,r,iw,idx,num,ha,truth⟩ := (h.code q).mp qQ
    have eq := (kpair_injective_l M tag' ((sg y).mp hy ▸ tag)).2
    obtain_dep ⟨D,dB,hd⟩ := h.section_trace_l Z hw oa hC hs hρ acc pC lt mw fn iw idx num ha (eq ▸ key) sg prod
    exact (ra_cut_unique_l Z.1 hd cut) ▸ dB
  · have ξB := ((h.height ξ).mp lt).1
    obtain_dep ⟨E,eB,he⟩ := (ja_value_closed_l (ZF.models_kpi_l Z) h.index.1 h.level).1.exists_l k .diff ξB ξB ξB
    have eq := Z.1.eq_of_same_members E V fun x => iff_of_false
      (fun ex => ((he x).mp ex).2 ((he x).mp ex).1) (fun vx => ne ⟨x,vx⟩)
    exact eq ▸ eB

end YesMetaZFC.SetTheory.InnerModel
