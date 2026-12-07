import YesMetaZFC.SetTheory.Pmax.Condition.HistoryCommonPrefix

/-! # 同末高度同末参数的完整传递迭代历史唯一性 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 同长原历史若在每个阶段读数相同，四张实际表相等。 -/
theorem co_history_tables_eq_l {ω z c κ J α T T' Q Q' G G' H H' : M.Domain}
    (a : Co_trans_history_d Z ω z c κ J α T Q G H)
    (a' : Co_trans_history_d Z ω z c κ J α T' Q' G' H')
    (same : ∀ i, M.mem i α → Co_history_stage_same_d i Q Q' G G' H H') :
    T = T' ∧ Q = Q' ∧ G = G' ∧ H = H' := by
  have rt : M.IsSetRelation I T := a.diagram.order.relation
  have rt' : M.IsSetRelation I T' := a'.diagram.order.relation
  have eT := rt.eq_of_pairMember_iff Z.1 rt' (fun i j => by
    constructor
    · intro ij
      have h := (a.diagram.order.bound i j ij).2
      exact (a.diagram.order.forward i j ij).elim (fun e => e.symm ▸ a'.diagram.order.refl j h) (fun e => a'.linear i j h e)
    · intro ij
      have h := (a'.diagram.order.bound i j ij).2
      exact (a'.diagram.order.forward i j ij).elim (fun e => e.symm ▸ a.diagram.order.refl j h) (fun e => a.linear i j h e))
  have eQ := a.diagram.model_function.1.eq_of_pairMember_iff Z.1 a'.diagram.model_function.1 (fun i c => by
    constructor
    · intro ic
      have hi := (a.diagram.model_domain i).mpr ⟨c,ic⟩
      exact ((same i hi).model c).mp ic
    · intro ic
      have hi := (a'.diagram.model_domain i).mpr ⟨c,ic⟩
      exact ((same i hi).model c).mpr ic)
  have entry {S Q G H Q' G' H' : M.Domain}
      (u : Co_trans_history_d Z ω z c κ J α S Q G H)
      (read : ∀ i, M.mem i α → Co_history_stage_same_d i Q Q' G G' H H') {p f : M.Domain}
      (pf : Rd_entry_d p f G) : Rd_entry_d p f G' := by
    have pT := (u.diagram.map_domain p).mpr ⟨f,pf⟩
    obtain_dep ⟨i,j,tag⟩ := u.diagram.order.relation p pT
    have ij : Rd_entry_d i j S := ⟨p,tag,pT⟩
    have h := (u.diagram.order.bound i j ij).2
    have jf := ((read j h).arrows i (u.diagram.order.forward i j ij) f).mp ⟨p,tag,pf⟩
    obtain_dep ⟨q,pair,qf⟩ := jf
    exact kpair_unique_l M Z.1 pair tag ▸ qf
  have eG := a.diagram.map_function.1.eq_of_pairMember_iff Z.1 a'.diagram.map_function.1 (fun p f =>
    ⟨entry a (fun i hi => same i hi),entry a' (fun i hi =>
      ⟨fun c => ((same i hi).model c).symm,fun k ki f => ((same i hi).arrows k ki f).symm,
        fun U => ((same i hi).filter U).symm⟩)⟩)
  have eH := a.steps.1.1.eq_of_pairMember_iff Z.1 a'.steps.1.1 (fun i U => ⟨fun h => by
    have hi := (a.filter_index i U h).1
    exact ((same i hi).filter U).mp h,
    fun h => by
      have hi := (a'.filter_index i U h).1
      exact ((same i hi).filter U).mpr h⟩)
  exact ⟨eT,eQ,eG,eH⟩

/-- 共同前缀逐行相同，较短的末行若是真初段便会使另一条历史的末高度严格增加。
    因而长度、模型表、箭头表、滤子表及两个指定末箭头全部相同。 -/
theorem co_history_unique_l
    {ω Ω z p P₀ α α' T T' Q Q' G G' H H' l l' d E V d' E' V' j j' κ₁ b : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (P : Co_pmax_condition_d Z ω Ω z p) (root : Co_row_d Z ω P.c P.D P.R P.k.val P.J.val P₀)
    (a : Co_trans_history_d Z ω z P.c P.k.val P.J.val α T Q G H)
    (a' : Co_trans_history_d Z ω z P.c P.k.val P.J.val α' T' Q' G' H')
    (last : M.SuccessorOf α l) (last' : M.SuccessorOf α' l')
    (ld : Rd_entry_d l d Q) (ld' : Rd_entry_d l' d' Q')
    (end₀ : Smem_d I d E V) (end₁ : Smem_d I d' E' V') (te₀ : M.TransitiveSet E) (te₁ : M.TransitiveSet E')
    (zj : It_map_d G z l j) (zj' : It_map_d G' z l' j')
    (kk : Rd_entry_d P.k.val κ₁ j) (kk' : Rd_entry_d P.k.val κ₁ j')
    (ab : Rd_entry_d P.a.val b j) (ab' : Rd_entry_d P.a.val b j') :
    α = α' ∧ l = l' ∧ T = T' ∧ Q = Q' ∧ G = G' ∧ H = H' ∧ d = d' ∧ E = E' ∧ V = V' ∧ j = j' := by
  let k := ZF.modelsKP Z
  have pre := co_history_common_prefix_l Z wf hw zero P root a a' last last'
    ld ld' end₀ end₁ te₀ te₁ zj zj' kk kk' ab ab'
  have zl := a.diagram.order.forward _ _ (a.diagram.map_bound_l Z zj)
  have zl' := a'.diagram.order.forward _ _ (a'.diagram.map_bound_l Z zj')
  have eq : l = l' := by
    rcases (a.diagram.order.ordinal.mem last.predecessor_mem).trichotomy Z.1
        (a'.diagram.order.ordinal.mem last'.predecessor_mem) (KP.difference_exists_d k)
        (KP.intersection_exists_d k l l') with eq | lt | gt
    · exact Z.1.eq_of_same_members l l' eq
    · have h := pre l last.predecessor_mem ((last' l).mpr (.inl lt))
      exact (KP.mem_irrefl_d k κ₁ (a'.critical_lt_l Z wf hw zero root last'.predecessor_mem lt
        ((h.arrows z zl j).mp zj) zj' kk kk')).elim
    · have h := pre l' ((last l').mpr (.inl gt)) last'.predecessor_mem
      exact (KP.mem_irrefl_d k κ₁ (a.critical_lt_l Z wf hw zero root last.predecessor_mem gt
        ((h.arrows z zl' j').mpr zj') zj kk' kk)).elim
  subst l'
  have eα := Z.1.eq_of_same_members α α' fun i => (last i).trans (last' i).symm
  subst α'
  obtain_dep ⟨eT,eQ,eG,eH⟩ := co_history_tables_eq_l Z a a' (fun i hi => pre i hi hi)
  have ed := a'.diagram.model_function.2 l d d' (((pre l last.predecessor_mem last.predecessor_mem).model d).mp ld) ld'
  have ej := a'.diagram.map_unique_l Z (((pre l last.predecessor_mem last.predecessor_mem).arrows z zl j).mp zj) zj'
  subst d'
  obtain_dep ⟨ee,ev⟩ := smdl_unique_l I end₀.1 end₁.1
  exact_pack ⟨rfl,rfl,eT,eQ,eG,eH,rfl,ee,ev,ej⟩

end YesMetaZFC.SetTheory.Pmax
