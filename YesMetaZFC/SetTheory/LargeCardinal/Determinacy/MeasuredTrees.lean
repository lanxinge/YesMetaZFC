import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.CollapseTest
import YesMetaZFC.SetTheory.Stationary.CountableSharpAbsorption
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureComplement
import YesMetaZFC.SetTheory.Card.Properties.SuccessorBound
open scoped YesMetaZFC.Tactic.Slim

/-! # 从查询树到可数测度池

用固定的坍缩坐标作泛型化，保留原树、原实数以及事先指定的完备度界。
只使用原吸收证明中与具体 sharp 查询无关的部分。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive Stationary Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

variable (J : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate Tm_input_d / tm_input_m (ω δ P Q Y F T S) bound in M using J,hE :=
  ⟪Fseq_space_d(ω,δ,P) ∧ co_subset_sat_l(P,Q) ∧ tc_forced_sat_l(ω,δ,Y,F,T,S)⟫

variable (hE : Extensional M) in
set_predicate Tm_output_d / tm_output_m (ω _δ P Q Y F T S) bound in M using hE :=
  ⟪cr_force_cover_sat_l(P,Q,ω,Y,F,T,S)⟫

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theoremₛ tm_countable_l (s : Nat → M.Domain) (onto : Function.Surjective s)
    {ω δ P Q Y F T S} (space : Fseq_space_d I ω δ P)
    (order : ∀ r t, Entry_d M r t Q ↔ M.mem r P ∧ M.mem t P ∧ M.MemberSubset t r)
    (test : Tc_forced_d I ω δ Y F T S) : Cr_force_cover_d P Q ω Y F T S := by
  intro b hb ne
  have O := td_cond_order_l CM order
  obtain ⟨ρ,checks,names⟩ := check_env_l (B := P) Z hb ([ω,Y,F,T,S].get)
  refine ⟨ρ.bound,checks,?_⟩
  refine forces_countable_l O Z s onto cr_tree_total_m cr_tree_total_m_freeClosed ⟨ρ.bound,fun _ => b⟩
    (fun i => names (.bound i)) hb ne ?_
  intro G gen gb η vals
  obtain ⟨e,base,_,_⟩ := check_map_l O Z gen gb
  have ground a := (gval_check_map_l O Z gen gb e base a (e a)).mpr rfl
  have hit := test.generic_l CM space order O gen e ground
  have same i : η.bound i = e ([ω,Y,F,T,S].get i) :=
    (qval_unique_l (vals i) (base _ _ (checks i)))
  let E := extension_l M Z P Q P G
  let ξ : Env E 5 := ⟨fun i => e ([ω,Y,F,T,S].get i),η.free⟩
  apply (Formula.closed_env_l _ cr_tree_total_m_freeClosed (show η.bound = ξ.bound from funext same)).mpr
  apply (cr_tree_total_sat_l (preserves_zf_l O Z gen) ξ).mpr
  exact fun x hx => hit x (fn0_function_l (ZF.modelsKP (preserves_zf_l O Z gen)) hx)

theoremₛ Tc_forced_d.cover_l {ω δ P Q Y F T S} (space : Fseq_space_d I ω δ P)
    (order : ∀ r t, Entry_d M r t Q ↔ M.mem r P ∧ M.mem t P ∧ M.MemberSubset t r)
    (test : Tc_forced_d I ω δ Y F T S) : Cr_force_cover_d P Q ω Y F T S := by
  have valid (N : Structure.{u}) (cn : N.Models ZFC) (s : Nat → N.Domain) (onto : Function.Surjective s)
      (ρ : Env N 8) (h : Formula.satisfies ρ tm_input_m) : Formula.satisfies ρ tm_output_m := by
    have zn := ZFC.models_zf_l cn
    obtain ⟨ps,order,force⟩ := (tm_input_sat_l (kp_pair_l (ZF.modelsKP zn)) zn.1 ρ).mp h
    exact (tm_output_sat_l zn.1 ρ).mpr (tm_countable_l cn s onto ps order force)
  let ρ : Env M 8 := envₛ[ω,δ,P,Q,Y,F,T,S]
  exact (tm_output_sat_l Z.1 ρ).mp (FirstOrderSemantics.countable_consequence_l _ _
    tm_input_m_freeClosed tm_output_m_freeClosed valid CM ρ ((tm_input_sat_l I Z.1 ρ).mpr ⟨space,order,test⟩))


theoremₛ tm_power_l {α κ P τ} (strong : M.IsStrongLimitCardinal I κ) (lt : M.mem α κ)
    (pow : M.IsPowerSetOf P α) (card : M.IsCardinalOf I τ P) : M.mem τ κ := by
  obtain ⟨u,uk,g,gu⟩ := ZF.ordinal_small_bound_l I Z strong.1.1 (strong.2 _ lt _ pow)
  obtain ⟨f,ft⟩ := card.2
  have small := ZF.exists_compositionInjection Z I ft.1 gu
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) card.1.1 strong.1.1 with eq | tk | kt
  · exact (ZF.cardinal_not_le_member_l I Z strong.1 uk (eq ▸ small)).elim
  · exact tk
  · obtain ⟨j,jt⟩ := ZF.exists_inclusionInjection Z I (card.1.1.transitive _ kt)
    obtain ⟨i,iu⟩ := small
    exact (ZF.cardinal_not_le_member_l I Z strong.1 uk (ZF.exists_compositionInjection Z I jt iu)).elim

theoremₛ tm_cover_l {ω m δ V Γ} (hw : M.IsOmega ω) (meas : Measurable_d I m)
    (rank : V_d I m V) (gv : M.mem Γ V) (dm : M.mem δ m) :
    ∃ ν W, M.mem ν m ∧ M.mem δ ν ∧ M.mem ω ν ∧ M.IsRegularCardinal I ν ∧
      M.IsStrongLimitCardinal I ν ∧ V_d I ν W ∧ M.mem Γ W := by
  obtain ⟨A,read,up⟩ := measurable_inaccessible_reflect_l CM hw meas
  obtain ⟨a,U,am,rU,sub⟩ := (ZF.v_unfold_l I Z rank Γ).mp gv
  obtain ⟨i,hi,ai,di⟩ : ∃ i, M.mem i m ∧ (a = i ∨ M.mem a i) ∧ (δ = i ∨ M.mem δ i) := by
    rcases meas.1.1.compare_eq_l Z.1 am dm with eq | ad | da
    · exact ⟨δ,dm,Or.inl eq,Or.inl rfl⟩
    · exact ⟨δ,dm,Or.inr ad,Or.inl rfl⟩
    · exact ⟨a,am,Or.inl rfl,Or.inr da⟩
  obtain ⟨ν,hν,iv⟩ := up i hi
  obtain ⟨vm,wv,reg,strong⟩ := (read ν).mp hν
  have ov := reg.isCardinal.1
  have av := ai.elim (fun eq => eq.symm ▸ iv) (ov.transitive _ iv _)
  have dv := di.elim (fun eq => eq.symm ▸ iv) (ov.transitive _ iv _)
  obtain ⟨W,rW⟩ := ZF.v_exists_l I Z ov
  exact ⟨ν,W,vm,dv,wv,reg,strong,rW,(ZF.v_unfold_l I Z rW Γ).mpr ⟨a,U,av,rU,sub⟩⟩

theoremₛ tm_budget_l {ω m ν V} (hw : M.IsOmega ω) (meas : Measurable_d I m) (vm : M.mem ν m)
    (wv : M.mem ω ν) (reg : M.IsRegularCardinal I ν) (strong : M.IsStrongLimitCardinal I ν)
    (rank : V_d I ν V) :
    ∃ P τ η W, Ic_rank_budget_d Z ω P τ η W ∧ M.mem η m ∧ M.mem V W := by
  letₛ P := ⟪𝒫(ω)⟫
  obtain ⟨τ,card⟩ := ZFC.cardinal_rep_l I CM P
  have tv := tm_power_l CM strong wv hP card
  obtain ⟨μ,η,W,budget,ve,hart,A,pow,card'⟩ := ic_rank_budget_at_l Z CM hw hP card reg wv tv
  have um := tm_power_l CM (meas.strong_limit_l I CM) vm pow card'
  obtain ⟨C,read,up⟩ := measurable_inaccessible_reflect_l CM hw meas
  have lim : M.IsLimitCardinal I m := by
    refine ⟨meas.1,fun a am => ?_⟩
    obtain ⟨b,hb,ab⟩ := up a am
    obtain ⟨bm,_,rb,_⟩ := (read b).mp hb
    exact ⟨b,bm,rb.isCardinal,ab⟩
  exact ⟨P,τ,η,W,budget,lim.hartogs_mem_l I Z um hart,ZF.v_mem_l I Z rank budget.rank ve⟩

theoremₛ tm_size_l {ω m θ W A D H} (hw : M.IsOmega ω) (meas : Measurable_d I m)
    (above : M.mem ω m) (rank : V_d I θ W) (tm : M.mem θ m)
    (sm : M.CardinalLessOrEqual I A ω) (dw : M.mem D W) (prod : M.IsCartesianProduct I H A D) :
    ∃ μ, M.mem μ m ∧ M.CardinalLessOrEqual I H μ := by
  obtain ⟨B,read,up⟩ := measurable_inaccessible_reflect_l CM hw meas
  obtain ⟨i,im,f,fi⟩ := ZFC.inaccessible_level_small_l I CM hw above (meas.regular_l I Z)
    (meas.strong_limit_l I CM) tm rank
  obtain ⟨μ,hμ,iμ⟩ := up i im
  obtain ⟨mm,wm,rm,_⟩ := (read μ).mp hμ
  obtain ⟨j,ji⟩ := ZF.exists_inclusionInjection Z I (rm.isCardinal.1.transitive _ iμ)
  obtain ⟨l,li⟩ := ZF.exists_inclusionInjection Z I (rm.isCardinal.1.transitive _ wm)
  obtain ⟨d,di⟩ := ZF.exists_inclusionInjection Z I (v_transitive_l I rank D dw)
  obtain ⟨q,qi⟩ := ZF.exists_compositionInjection Z I di fi
  obtain ⟨a,ai⟩ := sm
  exact ⟨μ,mm,ZF.infinite_product_l I Z hw ⟨rm.isCardinal,l,li⟩
    (ZF.exists_compositionInjection Z I ai li) (ZF.exists_compositionInjection Z I qi ji) prod⟩

theoremₛ Tc_low_d.absorb_l {ω η m B X i δ β} (hw : M.IsOmega ω)
    (seq : Wd_sequence_d I ω η) (bound : M.IsSetFunctionFromTo I η ω m) (meas : Measurable_d I m)
    (low : Tc_low_d I ω η m B X) (row : Rd_entry_d i δ η) (above : M.mem ω β) (below : M.mem β δ) :
    ∃ Γ Y F T S W τ χ H Y' F' T' S' U,
      Cr_absorb_measured_d CM ω Y F T S W τ χ β H Y' F' T' S' U ∧
      (∃ μ, M.mem μ m ∧ M.CardinalLessOrEqual I H μ) ∧
      Tc_trees_d I ω Γ Y F T S ∧ ∀ x, Fn0_d ω ω x →
        (Tp_projection_d I ω ω Y F T x ↔ M.mem x X) ∧
        (Tp_projection_d I ω ω Y F S x ↔ ¬ M.mem x X) := by
  obtain ⟨_,Γ,Y,F,T,S,trees,small,yes,no,all⟩ := low
  obtain ⟨cover,_⟩ := all.ground_l CM hw seq trees
  have disj x (p : Tp_projection_d I ω ω Y F T x) (q : Tp_projection_d I ω ω Y F S x) := no x q (yes x p)
  have dm := bound.output_mem_of_pairMember row
  have wd := seq.woodin i δ row
  obtain ⟨V₀,r₀⟩ := ZF.v_exists_l I Z meas.1.1
  obtain ⟨ν,V,vm,dv',wν,reg,strong,rank,gv⟩ := tm_cover_l CM hw meas r₀ (small _ r₀) dm
  have lim := reg.isLimitOrdinal
  obtain ⟨c,R,src,cert⟩ := zc_inaccessible_l CM hw wν reg strong rank
  have wv := ZF.v_ordinal_mem_l I Z rank wν
  have dv := ZF.v_ordinal_mem_l I Z rank dv'
  have yv := ZF.v_product_mem_l I Z rank lim wv gv trees.letters
  have fv := ZF.v_fseq_mem_l I Z rank lim hw wv yv trees.sequences
  have tv := v_subset_mem_l I rank fv trees.pos.1
  have sv := v_subset_mem_l I rank fv trees.neg.1
  obtain ⟨P,space⟩ := ZF.fseq_space_exists_l I Z hw δ
  obtain ⟨Q,order,O,rel⟩ := subset_order_l M Z P
  have pv := ZF.v_fseq_mem_l I Z rank lim hw wv dv space
  have qv := v_relation_mem_l I rank lim pv (fun t ht => by
    obtain ⟨p,q,pair⟩ := rel t ht
    obtain ⟨hp,hq,_⟩ := (order p q).mp ⟨t,pair,ht⟩
    exact ⟨p,hp,q,hq,pair⟩)
  have force := (all i δ δ row (fun _ h => h)).cover_l CM space order
  have localCover := Cr_force_cover_d.pull_l CM src (v_transitive_l I rank)
    ⟨ω,wv⟩ ⟨P,pv⟩ ⟨Q,qv⟩ ⟨Γ,gv⟩ ⟨Y,yv⟩ ⟨F,fv⟩ ⟨T,tv⟩ ⟨S,sv⟩ hw cert
    trees.letters trees.sequences trees.pos trees.neg O force
  have ranked : Cr_rank_cover_d CM ν V c R ω P Q Γ Y F T S :=
    ⟨rank,src,cert,wv,pv,qv,gv,yv,fv,tv,sv,localCover⟩
  have source := ranked.hull_l CM hw lim dv wd above below space order
    trees.letters trees.sequences trees.pos trees.neg disj
  obtain ⟨W,τ,θ,V',budget,tm,inside⟩ := tm_budget_l CM hw meas vm wν reg strong rank
  obtain ⟨χ,H,Y',F',T',S',U,towers,⟨_,_,sm,dw,prod⟩,_⟩ :=
    Cr_generic_source_d.absorption_l CM hw source budget inside
  have size := tm_size_l CM hw meas (meas.1.1.transitive _ vm _ wν) budget.rank tm sm dw prod
  refine ⟨Γ,Y,F,T,S,W,τ,χ,H,Y',F',T',S',U,towers,size,trees,fun x fx =>
    ⟨⟨yes x,?_⟩,⟨no x,?_⟩⟩⟩
  · exact fun hx => (cover x (fn0_function_l (ZF.modelsKP Z) fx)).resolve_right fun p => no x p hx
  · exact fun hx => (cover x (fn0_function_l (ZF.modelsKP Z) fx)).resolve_left fun p => hx (yes x p)

end YesMetaZFC.SetTheory.LargeCardinal
