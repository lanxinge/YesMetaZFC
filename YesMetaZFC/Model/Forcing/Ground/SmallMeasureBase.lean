import YesMetaZFC.Model.Forcing.Names.CheckPools
import YesMetaZFC.Model.Forcing.Ground.TreeShift
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.DiagonalMeasure
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 小强迫中的旧测度基 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} {B R z b : M.Domain} {G : M.Domain → Prop}
variable {Z : M.Models ZF}

set_predicate Sm_hit_d / sm_hit_m (b t p a) in M :=
  ⟪∃ s, check_sat_l(b, a, s) ∧ rd_entry0_sat_l(s, p, t)⟫


/-- 用实际子集名字读取每个旧元素在哪些已接受条件下进入新集合。 -/
theorem sm_trace_l (O : Cond_order_d M B R z) (gen : Generic_d M B R z G) (hb : G b)
    {e : M.Domain → (extension_l M Z B R z G).Domain} (ei : Function.Injective e)
    (ec : ∀ a t, Check_d M b a t → Qval_d M B R z G t (e a))
    {D} {X : (extension_l M Z B R z G).Domain}
    (sub : (extension_l M Z B R z G).MemberSubset X (e D)) :
    ∃ t, ∀ a, (extension_l M Z B R z G).mem (e a) X ↔ ∃ p, G p ∧ Sm_hit_d b t p a := by
  have hbB := (gen.proper b hb).1
  obtain_dep ⟨d,cd,_,_⟩ := zf_check_l M Z hbB D
  obtain ⟨W,pool⟩ := ck_pool_exists_l Z hbB D
  obtain_dep ⟨t,ht,tx⟩ := pool.represent_l Z O hbB cd gen (ec D d cd) sub
  refine ⟨t,fun a => (qval_mem_l O Z gen tx).trans ⟨?_,?_⟩⟩
  · rintro ⟨s,p,⟨v,pair,hv⟩,hp,sv⟩
    obtain_dep ⟨s',p',a',pair',_,_,cs⟩ := (pool t).mp ht v hv
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair' pair
    obtain rfl := ei (qval_unique_l (ec a' s' cs) sv)
    exact_pack ⟨p',hp,s',cs,v,pair,hv⟩
  · rintro ⟨p,hp,s,cs,entry⟩
    exact ⟨s,p,entry,hp,ec a s cs⟩

/-- 把小条件域上的实际测度一族按单射排进 κ 以内的序数。 -/
theorem sm_inter_l (Z : M.Models ZF) {κ D U μ k F : M.Domain}
    (top : M.mem D U) (complete : Ed_complete_d κ D U) (hμ : M.mem μ κ)
    (size : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) k B μ)
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) F B U) :
    ∃ C, M.mem C U ∧ ∀ p, M.mem p B → ∀ A, Rd_entry_d p A F → M.MemberSubset C A := by
  classical
  let I := kp_pair_l (ZF.modelsKP Z)
  let ρ : Env M 4 := ⟨fun i => [B,k,F,D].get i,fun _ => B⟩
  let φ : BinarySchema 4 := {
    code := closedₛ .disj
      (Formula.existsMem (.bound 2) (.conj
        (rd_entry0_m .newest (.bound 2) (.bound 4))
        (rd_entry0_m .newest (.bound 1) (.bound 5))))
      (.conj (.neg (Formula.existsMem (.bound 2) (rd_entry0_m .newest (.bound 2) (.bound 4))))
        (Formula.extensionalEq .newest (.bound 5))) }
  have read i A : φ.denote ρ i A ↔
      (∃ p, M.mem p B ∧ Rd_entry_d p i k ∧ Rd_entry_d p A F) ∨
      (¬ ∃ p, M.mem p B ∧ Rd_entry_d p i k) ∧ A = D := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_disj_iff,Formula.satisfies_neg_iff,Formula.satisfies_extensionalEq_iff_eq Z.1,
      rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨H,hH,graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := μ) (target := U) (by
    intro i _
    by_cases h : ∃ p, M.mem p B ∧ Rd_entry_d p i k
    · obtain_dep ⟨p,hp,pi⟩ := h
      obtain_dep ⟨A,_,pA⟩ := fn.2.2 p hp
      exact ⟨A,(read i A).mpr (Or.inl ⟨p,hp,pi,pA⟩)⟩
    · exact ⟨D,(read i D).mpr (Or.inr ⟨h,rfl⟩)⟩) (by
      intro i _ A A' h h'
      rcases (read i A).mp h with ⟨p,hp,pi,pA⟩ | ⟨no,rfl⟩ <;>
        rcases (read i A').mp h' with ⟨q,hq,qi,qA⟩ | ⟨no',rfl⟩
      · have eq := size.2 p q i pi qi
        exact fn.1.2 p A A' pA (eq ▸ qA)
      · exact (no' ⟨p,hp,pi⟩).elim
      · exact (no ⟨q,hq,qi⟩).elim
      · rfl) (by
        intro i A _ h
        rcases (read i A).mp h with ⟨p,_,_,pA⟩ | ⟨_,rfl⟩
        · exact fn.output_mem_of_pairMember pA
        · exact top)
  obtain_dep ⟨C,hC,law⟩ := complete μ hμ H (fn0_of_function_l (ZF.modelsKP Z) hH)
  refine ⟨C,hC,fun p hp A pA x hx => ?_⟩
  obtain_dep ⟨i,hi,pi⟩ := size.1.2.2 p hp
  exact ((law x).mp hx).2 i hi A (fn.output_mem_of_pairMember pA)
    ((graph i A).mpr ⟨hi,(read i A).mpr (Or.inl ⟨p,hp,pi,pA⟩)⟩)

end YesMetaZFC.Model.Forcing.Internal





