import YesMetaZFC.SetTheory.Pmax.Closure.DescendingLowerBound
import YesMetaZFC.SetTheory.Pmax.Condition.FamilyBudget
import YesMetaZFC.SetTheory.Pmax.Condition.HistoryRoot
import YesMetaZFC.SetTheory.Card.Cofinality.Countable

/-! # 用已有准备定理把下降链实码放入实际条件 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Descriptive Relative
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 对单元素谓词应用已有的准备加强。根处的传递坍塌是原根，因此根行已包含指定实数。 -/
theorem co_prepared_contains_binary_l {ω Ω Λ m B₀ K₀ z p b : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (hΛ : M.IsOrdinal Λ) (wΛ : M.mem ω Λ)
    (cof : ∀ a, M.mem a Λ → ∃ c, M.mem c Λ ∧ M.mem a c ∧ Woodin_d I c)
    (Λm : M.mem Λ m) (meas : Measurable_d I m) (baire : Baire_d I ω B₀) (tc : Tc_d B₀ K₀)
    (P : Co_pmax_condition_d Z ω Ω z p) (bin : Bc_binary_d ω b) :
    ∃ q, ∃ Q : Co_pmax_condition_d Z ω Ω z q, M.mem b Q.D ∧ Co_pmax_lt_d Z P Q := by
  have bf := fn0_function_l K bin.1
  have bb := (baire.2 b).mpr bf
  have kpI := ZF.models_kpi_l Z
  have hk : La_d K₀ K₀ := la_seed_l K₀ kpI
  have bLa := la_transitive_l K₀ kpI tc.1 hk (tc.1 B₀ tc.2.1 b bb)
  have BLa := la_transitive_l K₀ kpI tc.1 hk tc.2.1
  let φ : Delta0UnarySchema 1 := {code := closedₛ Formula.extensionalEq .newest (.bound 1),delta0 := deltaₛ .atom ..}
  let ρ : Env M 1 := ⟨fun _ => b,fun _ => b⟩
  obtain_dep ⟨A,la,cut⟩ := la_separation_l K₀ kpI tc.1 φ ρ (fun _ => bLa) BLa
  have read x : M.mem x A ↔ M.mem x B₀ ∧ x = b := by
    exact (cut x).trans (and_congr_right fun _ => by
      apply (UnarySchema.read_open _ _ ρ x).trans
      exact Formula.satisfies_extensionalEq_iff_eq Z.1 (ρ.push x) .newest (.bound 1))
  have bA := (read b).mpr ⟨bb,rfl⟩
  obtain_dep ⟨q,s,x,v,Q,code,lt⟩ := co_pmax_prepare_lr_l CM hw wf hΩ hΛ wΛ cof Λm meas
    baire tc la (fun x hx => ((read x).mp hx).1) zero P
  have wΩ := cl_omega_below_hartogs_l K hw hΩ
  obtain_dep ⟨e,id⟩ := ZF.exists_identityBijection Z I ω
  have regular := ZFC.hartogs_regular_l I CM hw ⟨ZF.omega_cardinal_l I Z hw,e,id.1⟩ hΩ
  obtain ⟨HΩ,hH⟩ := ZF.h_exists_l I Z regular.isCardinal
  have wH := ZF.h_ordinal_l I Z regular.isLimitOrdinal hH wΩ
  have bH : Hmem_d I Ω b :=
    (hH b).mp (kq_function_hmem_l Z hw regular.isLimitOrdinal wΩ hH wH wH bf)
  obtain_dep ⟨z₁,α,T,Q₁,G,H,f,zEmpty,len,diag,lin,root,steps,limits,_,_,_,_⟩ :=
    co_history_root_l Z hw Q.src.1 Q.k.property Q.J.property
  have eq := Z.1.eq_of_same_members z₁ z (fun x => iff_of_false (zEmpty x) (zero x))
  subst z₁
  obtain_dep ⟨o,empty,ow⟩ := hw.1.1
  have zw : M.mem z ω := (Z.1.eq_of_same_members o z (fun x => iff_of_false (empty x) (zero x))) ▸ ow
  have bound (i : M.Domain) (hi : M.mem i α) : i = Ω ∨ M.mem i Ω := by
    have eq := ((len i).mp hi).elim (fun iz => (zero i iz).elim) (Z.1.eq_of_same_members i z)
    exact .inr (eq.symm ▸ hΩ.1.transitive ω wΩ z zw)
  obtain_dep ⟨Y,c,R,g,A',tr,src,map,leg,_,_,trace,truth⟩ :=
    Q.stages α T Q₁ G H z bound diag lin root steps limits len.predecessor_mem
  have sentence : Kh_truth_d A (Hmem_d I Ω) (.existsE (.holds (0 : Fin 1))) Fin.elim0 :=
    ⟨b,bH,bA⟩
  obtain_dep ⟨b',inside,bb'⟩ := (truth 0 (.existsE (.holds (0 : Fin 1))) Fin.elim0 (fun i => Fin.elim0 i)).mpr sentence
  obtain_dep ⟨b'A,b'Y⟩ := (trace b').mp bb'
  have bY : M.mem b Y := ((read b').mp b'A).2 ▸ b'Y
  obtain_dep ⟨d,X,S,p,j,zd,xmdl,_,bij,jmap,_⟩ := leg
  have eq := diag.model_function.2 z d Q.c zd root
  obtain_dep ⟨xEq,sEq⟩ := smdl_unique_l I (eq ▸ xmdl) Q.src.1
  subst d X S
  have iso : Wc_iso_d Q.D Q.R Y j :=
    ⟨tr,fn0_of_function_l K bij.1.1,bij.2,fun a _ b _ u _ au bu => bij.1.2 a b u au bu,
      fun a _ b _ u hu w hw au bw => (jmap.relation_l I Z ‹M.IsOmega ω› Q.src.1 src.1 au bw).trans
        ⟨fun h => ((src.2 u w).mp h).2.2,fun h => (src.2 u w).mpr ⟨hu,hw,h⟩⟩⟩
  obtain_dep ⟨g,gf,gr⟩ := fn0_identity_l K Q.D
  have trivial : Wc_iso_d Q.D Q.R Q.D g :=
    ⟨Q.transitive,gf,fun b hb => ⟨b,hb,(gr b b).mpr ⟨hb,rfl⟩⟩,
      fun _ _ _ _ _ _ au bu => ((gr _ _).mp au).2.trans ((gr _ _).mp bu).2.symm,
      fun a ha b hb u hu w hw au bw => by
        have ea := ((gr a u).mp au).2
        have eb := ((gr b w).mp bw).2
        exact ea ▸ eb ▸ (Q.src.2 a b).trans ⟨fun h => h.2.2,fun h => ⟨ha,hb,h⟩⟩⟩
  have bD : M.mem b Q.D := (iso.unique_l Z trivial) ▸ bY
  exact ⟨q,Q.condition_l CM code,bD,lt⟩

/-- 在已有 LR 准备定理的同一大基数背景下，任意实际严格下降链都有实际下界。 -/
theorem cl_descending_lower_bound_lr_l {ω Ω Λ m B₀ K₀ z E : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (hΛ : M.IsOrdinal Λ) (wΛ : M.mem ω Λ)
    (cof : ∀ a, M.mem a Λ → ∃ c, M.mem c Λ ∧ M.mem a c ∧ Woodin_d I c)
    (Λm : M.mem Λ m) (meas : Measurable_d I m) (baire : Baire_d I ω B₀) (tc : Tc_d B₀ K₀)
    (chain : M.IsSetFunction I E) (dom : M.IsDomainOf I ω E)
    (step : ∀ {i j p q}, M.SuccessorOf j i → Rd_entry_d i p E → Rd_entry_d j q E →
      ∃ (P : Co_pmax_condition_d Z ω Ω z p) (Q : Co_pmax_condition_d Z ω Ω z q), Co_pmax_lt_d Z P Q) :
    ∃ q, ∃ Q : Co_pmax_condition_d Z ω Ω z q,
      ∀ i p, Rd_entry_d i p E → ∀ P : Co_pmax_condition_d Z ω Ω z p, Co_pmax_lt_d Z P Q := by
  obtain_dep ⟨b,bin,read⟩ := cl_descending_lower_bound_code_l CM wf hw zero hΩ chain dom step
  obtain_dep ⟨i,_,iw⟩ := hw.1.1
  obtain_dep ⟨p,ip⟩ := (dom i).mp iw
  obtain ⟨P⟩ := cl_chain_condition_roots_l CM hw dom step i p ip
  obtain_dep ⟨q,Q,bQ,_⟩ := co_prepared_contains_binary_l CM wf hw zero hΩ hΛ wΛ cof Λm meas baire tc P bin
  obtain_dep ⟨q',Q',_,_,lower⟩ := read q Q bQ
  exact ⟨q',Q',lower⟩

variable (ext : Extensional M) in
private set_predicate Cl_first_condition_d / cl_first_condition_m (E i) in M using ext :=
  ⟪∃ p, rd_entry0_sat_l(i,p,E) ∧ ∀ j ∈ i, ¬ rd_entry0_sat_l(j,p,E)⟫

/-- 对实际非增链，最终常值时直接取末值，否则取首次出现下标中的实际严格共尾子链。 -/
theorem cl_nonincreasing_lower_bound_lr_l {ω Ω Λ m B₀ K₀ z E : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (hΛ : M.IsOrdinal Λ) (wΛ : M.mem ω Λ)
    (cof : ∀ a, M.mem a Λ → ∃ c, M.mem c Λ ∧ M.mem a c ∧ Woodin_d I c)
    (Λm : M.mem Λ m) (meas : Measurable_d I m) (baire : Baire_d I ω B₀) (tc : Tc_d B₀ K₀)
    (chain : M.IsSetFunction I E) (dom : M.IsDomainOf I ω E)
    (roots : ∀ i p, Rd_entry_d i p E → Nonempty (Co_pmax_condition_d Z ω Ω z p))
    (desc : ∀ {i j p q}, M.mem i j → Rd_entry_d i p E → Rd_entry_d j q E →
      ∀ (P : Co_pmax_condition_d Z ω Ω z p) (Q : Co_pmax_condition_d Z ω Ω z q),
        p = q ∨ Co_pmax_lt_d Z P Q) :
    ∃ q, ∃ Q : Co_pmax_condition_d Z ω Ω z q,
      ∀ i p, Rd_entry_d i p E → ∀ P : Co_pmax_condition_d Z ω Ω z p, p = q ∨ Co_pmax_lt_d Z P Q := by
  classical
  have o := hw.isOrdinal K
  by_cases constant : ∃ i p, Rd_entry_d i p E ∧ ∀ j q, M.mem i j → Rd_entry_d j q E → q = p
  · obtain_dep ⟨i,p,ip,tail⟩ := constant
    obtain ⟨P⟩ := roots i p ip
    refine ⟨p,P,fun j q jq Q => ?_⟩
    rcases o.wellOrder.linear.compare j ((dom j).mpr ⟨q,jq⟩) i ((dom i).mpr ⟨p,ip⟩) with eq | ji | ij
    · exact .inl (chain.2 i q p (Z.1.eq_of_same_members j i eq ▸ jq) ip)
    · exact desc ji jq ip Q P
    · exact .inl (tail j q ij jq)
  let η : Env M 1 := ⟨fun _ => E,fun _ => E⟩
  let φ : UnarySchema 1 := {code := closedₛ cl_first_condition_m (.bound 1) .newest}
  have sat i : φ.denote η i ↔ Cl_first_condition_d E i := readₛ cl_first_condition_sat_l Z.1 (η.push i) ..
  obtain_dep ⟨B,hB⟩ := ZF.separation_exists_d Z φ η ω
  have read i : M.mem i B ↔ M.mem i ω ∧ Cl_first_condition_d E i :=
    (hB i).trans (and_congr_right fun _ => sat i)
  have sub : M.MemberSubset B ω := fun i hi => ((read i).mp hi).1
  have cofinal : M.IsCofinalSubset B ω := ⟨hw.isLimitOrdinal K,sub,by
    intro i
    refine ⟨?_,fun ⟨j,jB,ij⟩ => o.transitive j (sub j jB) i ij⟩
    intro iw
    obtain_dep ⟨p,ip⟩ := (dom i).mp iw
    have later : ∃ j q, M.mem i j ∧ Rd_entry_d j q E ∧ q ≠ p := by
      refine Classical.byContradiction fun h => ?_
      exact constant ⟨i,p,ip,fun j q ij jq => Classical.byContradiction fun ne => h ⟨j,q,ij,jq,ne⟩⟩
    obtain_dep ⟨j,q,ij,jq,ne⟩ := later
    have first (k : M.Domain) (kq : Rd_entry_d k q E) :
        ∃ t, Rd_entry_d t q E ∧ ∀ s, M.mem s t → ¬ Rd_entry_d s q E := by
      induction k using wf.induction with
      | h k ih =>
        by_cases h : ∃ s, M.mem s k ∧ Rd_entry_d s q E
        · obtain_dep ⟨s,sk,sq⟩ := h
          exact ih s sk sq
        · exact ⟨k,kq,fun s sk sq => h ⟨s,sk,sq⟩⟩
    obtain_dep ⟨t,tq,min⟩ := first j jq
    have tw := (dom t).mpr ⟨q,tq⟩
    refine ⟨t,(read t).mpr ⟨tw,q,tq,min⟩,?_⟩
    rcases o.wellOrder.linear.compare i iw t tw with eq | it | ti
    · exact (ne (chain.2 t p q (Z.1.eq_of_same_members i t eq ▸ ip) tq).symm).elim
    · exact it
    · obtain ⟨P⟩ := roots i p ip
      obtain ⟨Q⟩ := roots j q jq
      rcases desc ti tq ip Q P with eq | qp
      · exact (ne eq).elim
      rcases desc ij ip jq P Q with eq | pq
      · exact (ne eq.symm).elim
      exact (Co_pmax_lt_d.irrefl_l Z Q (co_pmax_lt_trans_l CM wf hw zero Q P Q qp pq)).elim⟩
  obtain_dep ⟨F,ff,ord⟩ := ZF.cc_strict_cofinal_l I Z hw cofinal (ZF.exists_inclusionInjection Z I sub)
  obtain_dep ⟨A,rng⟩ := rd_fun_exists_l K .range E E E
  have ef : M.IsSetFunctionFromTo I E ω A := ⟨chain,dom,fun i iw => by
    obtain_dep ⟨p,ip⟩ := (dom i).mp iw
    exact ⟨p,(rng p).mpr ⟨i,ip⟩,ip⟩⟩
  have fw : M.IsSetFunctionFromTo I F ω ω := ⟨ff.1,ff.2.1,fun i iw => by
    obtain_dep ⟨j,jB,ij⟩ := ff.2.2 i iw
    exact ⟨j,sub j jB,ij⟩⟩
  obtain_dep ⟨D,df,comp⟩ := ZF.exists_compositionFunction Z I fw ef
  have step {i j p q} (ij : M.SuccessorOf j i) (ip : Rd_entry_d i p D) (jq : Rd_entry_d j q D) :
      ∃ (P : Co_pmax_condition_d Z ω Ω z p) (Q : Co_pmax_condition_d Z ω Ω z q), Co_pmax_lt_d Z P Q := by
    obtain_dep ⟨iw,k,ik,kp⟩ := (comp i p).mp ip
    obtain_dep ⟨jw,t,jt,tq⟩ := (comp j q).mp jq
    have kt := ord.isIncreasing.2 i iw j jw ij.predecessor_mem k t ik jt
    obtain ⟨P⟩ := roots k p kp
    obtain ⟨Q⟩ := roots t q tq
    rcases desc kt kp tq P Q with eq | lt
    · obtain_dep ⟨s,ts,min⟩ := ((read t).mp (ff.output_mem_of_pairMember jt)).2
      have es := chain.2 t q s tq ts
      exact (min k kt (es ▸ eq ▸ kp)).elim
    · exact ⟨P,Q,lt⟩
  obtain_dep ⟨q,Q,lower⟩ := cl_descending_lower_bound_lr_l CM wf hw zero hΩ hΛ wΛ cof Λm meas baire tc
    df.1 df.2.1 step
  refine ⟨q,Q,fun i p ip P => .inr ?_⟩
  obtain_dep ⟨Y,rg,un⟩ := ord.isLimit.2.2
  obtain_dep ⟨j,jY,ij⟩ := (un i).mp ((dom i).mpr ⟨p,ip⟩)
  obtain_dep ⟨k,kj⟩ := (rg j).mp jY
  obtain_dep ⟨r,jr⟩ := (dom j).mp (fw.output_mem_of_pairMember kj)
  have kr := (comp k r).mpr ⟨fw.input_mem_of_pairMember kj,j,kj,jr⟩
  obtain ⟨R⟩ := roots j r jr
  rcases desc ij ip jr P R with eq | lt
  · subst r
    exact lower k p kr P
  · exact co_pmax_lt_trans_l CM wf hw zero P R Q lt (lower k r kr R)

end YesMetaZFC.SetTheory.Pmax
