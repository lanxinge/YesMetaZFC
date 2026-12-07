import YesMetaZFC.Model.SetTheory.EM.Realization
import YesMetaZFC.SetTheory.Card.FiniteImage
import YesMetaZFC.SetTheory.Card.FiniteOrdinal

/-! # 实际弱 Skolem 项的有限序数支撑 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

/-- 从实际项的参数图提取不可分辨元的指标集。即使项长度是模型内非标准自然数，
    指标集仍内部有限，因而在极限长度的枚举中有严格上界。 -/
theorem Et_flat_d.support_l (z : M.Models ZF)
    {ω c X u B C T S D f κ H e t : M.Domain}
    (terms : Et_flat_d (kp_pair_l (ZF.modelsKP z)) ω c X u B C T S D f)
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal κ)
    (enum : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP z)) e κ H)
    (ht : M.mem t D) :
    ∃ l s A β, KPair_d M t l s ∧ M.mem β κ ∧ Finite_d (kp_pair_l (ZF.modelsKP z)) ω A ∧
      M.MemberSubset A β ∧
      ∀ i, M.mem i A ↔ ∃ x j, Rd_entry_d i x e ∧ Rd_entry_d j x s := by
  let k := ZF.modelsKP z
  let I := kp_pair_l k
  obtain_dep ⟨l,lT,s,hs,pair⟩ := (terms.domain t).mp ht
  obtain_dep ⟨n,hn,fn⟩ := (terms.params s).mp hs
  obtain ⟨Y,range⟩ := ZF.exists_range_of_setFunction z I fn.1 fn.2.1
  have sy : M.IsSetFunctionFromTo I s n Y :=
    ⟨fn.1,fn.2.1,fun i hi => (fn.2.2 i hi).imp fun x hx => ⟨(range x).mpr ⟨i,hx.2⟩,hx.2⟩⟩
  have yFinite : Finite_d I ω Y := ZF.finite_image_l I z hw
    ⟨n,hn,ZF.exists_inclusionInjection z I (source := n) (fun _ h => h)⟩ sy (fun x hx => by
      obtain ⟨i,ix⟩ := (range x).mp hx
      exact ⟨i,sy.input_mem_of_pairMember ix,ix⟩)
  let σ : Env M 2 := ⟨fun i => [Y,e].get i,fun _ => Y⟩
  let φ : UnarySchema 2 := { code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3)) }
  obtain ⟨A,sep⟩ := ZF.separation_exists_d z φ σ κ
  have support i : M.mem i A ↔ ∃ x j, Rd_entry_d i x e ∧ Rd_entry_d j x s := by
    have sat : φ.denote σ i ↔ ∃ x, M.mem x Y ∧ Rd_entry_d i x e := by
      simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,rd_entry0_sat_l z.1]
      rfl
    refine (sep i).trans ((and_congr_right fun _ => sat).trans ⟨?_,?_⟩)
    · rintro ⟨_,x,hx,ix⟩
      obtain ⟨j,jx⟩ := (range x).mp hx
      exact ⟨x,j,ix,jx⟩
    · rintro ⟨x,j,ix,jx⟩
      exact ⟨enum.1.1.input_mem_of_pairMember ix,x,(range x).mpr ⟨j,jx⟩,ix⟩
  have sub : M.MemberSubset A κ := fun i hi => ((sep i).mp hi).1
  obtain ⟨g,cut⟩ := ZF.exists_restriction z I e A
  have fg := cut.isSetFunctionFromTo enum.1.1 sub
  have gY : M.IsSetInjectionFromTo I g A Y := by
    refine ⟨⟨fg.1,fg.2.1,?_⟩,?_⟩
    · intro i hi
      obtain_dep ⟨x,j,ix,jx⟩ := (support i).mp hi
      exact ⟨x,(range x).mpr ⟨j,jx⟩,(cut.2 i x).mpr ⟨hi,ix⟩⟩
    · intro i j x ix jx
      exact enum.1.2 i j x ((cut.2 i x).mp ix).2 ((cut.2 j x).mp jx).2
  obtain_dep ⟨n',hn',f',bound⟩ := yFinite
  have finite : Finite_d I ω A := ⟨n',hn',ZF.exists_compositionInjection z I gY bound⟩
  by_cases ne : ∃ x, M.mem x A
  · obtain_dep ⟨i,hi,max⟩ := ZF.finite_max_l I z hw lim.1 finite sub ne
    obtain_dep ⟨β,hβ,iβ⟩ := lim.2.2 i (sub i hi)
    exact_pack ⟨l,s,A,β,pair,hβ,finite,fun j hj => (max j hj).elim
      (fun ji => (lim.1.mem hβ).transitive i iβ j ji) (fun eq => eq.symm ▸ iβ),support⟩
  · obtain ⟨β,hβ⟩ := lim.2.1
    exact_pack ⟨l,s,A,β,pair,hβ,finite,fun j hj => (ne ⟨j,hj⟩).elim,support⟩

/-- 商的任何实际取值都有一个带真实有限序数支撑的代表。 -/
theorem Et_quotient_d.support_l (z : M.Models ZF)
    {ω c X u B C T S D f κ H e R E q Q v P a x : M.Domain}
    (terms : Et_flat_d (kp_pair_l (ZF.modelsKP z)) ω c X u B C T S D f)
    (quotient : Et_quotient_d D f X R E q Q v P)
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal κ)
    (enum : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP z)) e κ H)
    (ax : Rd_entry_d a x v) :
    ∃ t l s A β, Rd_entry_d t a q ∧ Rd_entry_d t x f ∧ KPair_d M t l s ∧ M.mem β κ ∧
      Finite_d (kp_pair_l (ZF.modelsKP z)) ω A ∧ M.MemberSubset A β ∧
      ∀ i, M.mem i A ↔ ∃ y j, Rd_entry_d i y e ∧ Rd_entry_d j y s := by
  let k := ZF.modelsKP z
  obtain ⟨t,ta⟩ := (quotient.classes.range a).mp (quotient.values.bound_l ax).1
  have ht := (quotient.classes.function.bound_l ta).1
  obtain_dep ⟨y,_,ty⟩ := terms.graph.2.2 t ht
  have eq := (fn0_function_l k quotient.values).1.2 a y x (quotient.commute t a y ta ty) ax
  obtain_dep ⟨l,s,A,β,code,hβ,finite,bound,support⟩ := terms.support_l z hw lim enum ht
  exact_pack ⟨t,l,s,A,β,ta,eq ▸ ty,code,hβ,finite,bound,support⟩

end YesMetaZFC.SetTheory.Internal
