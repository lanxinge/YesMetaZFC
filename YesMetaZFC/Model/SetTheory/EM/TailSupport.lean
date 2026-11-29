import YesMetaZFC.Model.SetTheory.EM.TailIndependence
import YesMetaZFC.SetTheory.Definitional.Project.PureLift

/-! # 极限指标前的标准有限项支撑 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 标准项的尾部支撑跨过极限指标时，若实际项值低于分隔点，就能把整个尾部
    移到分隔点之前。头部、基集常元、标签及实际值全都保持。 -/
theorem st_sh30_l (z : M.Models ZF) {ω κ U H e β cβ c X R B u C P T D K : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ) (lim : M.IsLimitOrdinal β) (hβ : M.mem β κ)
    (src : Smem_d (kp_pair_l (ZF.modelsKP z)) c X R) (tr : M.TransitiveSet X)
    (sub : M.MemberSubset κ X) (base : M.MemberSubset B X)
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP z)) ω c X u C P T D K)
    (measure : Nm_measure_d κ U) (hH : M.mem H U)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP z)) ω c X B u H)
    (enum : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) e κ H)
    (step : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP z)) e κ) (cut : Rd_entry_d β cβ e)
    {r n m : Nat} (i : Fin r → M.Domain) (j : Fin (n+1) → M.Domain)
    (h : Fin r → M.Domain) (b : Fin (n+1) → M.Domain) (p : Fin m → M.Domain)
    (hi : ∀ k, M.mem (i k) β) (oi : ∀ k l, k < l → M.mem (i k) (i l))
    (nj : ∀ k, ¬ M.mem (j k) β) (oj : ∀ k l, k < l → M.mem (j k) (j l))
    (eh : ∀ k, Rd_entry_d (i k) (h k) e) (eb : ∀ k, Rd_entry_d (j k) (b k) e)
    (hp : ∀ i, M.mem (p i) B)
    (s : Wt_term_m (Fin (n+1+(r+m+1))) (St_label_m (kp_pair_l (ZF.modelsKP z)) ω T))
    {x : M.Domain} (below : M.mem x cβ)
    (eval : Wt_eval_d (kp_pair_l (ZF.modelsKP z)) K (Fin.addCases b (Pr_values_l h p u))
      (St_realize_m (kp_pair_l (ZF.modelsKP z)) s) x) :
    ∃ a : Fin (n+1) → M.Domain, (∀ k, ∃ ξ, M.mem ξ β ∧ Rd_entry_d ξ (a k) e) ∧
      Wt_eval_d (kp_pair_l (ZF.modelsKP z)) K (Fin.addCases a (Pr_values_l h p u))
        (St_realize_m (kp_pair_l (ZF.modelsKP z)) s) x := by
  let k := ZF.modelsKP z
  let I := kp_pair_l k
  let N := smdl_structure_l I (R := R) src.1.2.1
  let ux := weak.point
  let d := n+1+(r+m+1)
  let u₀ : Term (d+1) := .bound (((Fin.last (r+m)).natAdd (n+1)).castSucc)
  let x₀ : Term (d+1) := .bound (Fin.last d)
  let v (i : Fin d) : Term (d+1) := .bound i.castSucc
  let ψ := st_term_m I s v u₀ x₀
  let φ := pure_raise_m ψ
  have φc := pure_raise_closed_l ψ (st_term_closed_l I s v u₀ x₀ (fun _ => rfl) rfl rfl)
  have HK := measure.ultra.1.1 H hH
  have hh i := enum.output_mem_of_pairMember (eh i)
  have hb i := enum.output_mem_of_pairMember (eb i)
  have incH k l kl := step.2 _ (enum.input_mem_of_pairMember (eh k)) _ (enum.input_mem_of_pairMember (eh l))
    (oi k l kl) _ _ (eh k) (eh l)
  have incB k l kl := step.2 _ (enum.input_mem_of_pairMember (eb k)) _ (enum.input_mem_of_pairMember (eb l))
    (oj k l kl) _ _ (eb k) (eb l)
  have xr : M.mem x (b 0) := by
    have jκ := enum.input_mem_of_pairMember (eb 0)
    rcases ord.wellOrder.linear.compare β hβ (j 0) jκ with eq | lt | gt
    · have same := enum.1.2 β cβ (b 0) cut ((z.1.eq_of_same_members β (j 0) eq).symm ▸ eb 0)
      exact same ▸ below
    · have cb := step.2 _ hβ _ jκ lt _ _ cut (eb 0)
      exact (ord.mem (HK _ (hb 0))).transitive cβ cb x below
    · exact (nj 0 gt).elim
  obtain ⟨a,ha,early,incA,hA,ab⟩ := ti_earlier_tuple_l z ord lim hβ enum step i j h b hi oi nj eh eb
  let pv := Pr_values_l h p u
  let px : ∀ i, M.mem (pv i) X := fun i =>
    (pr_env_l I (R := R) src.1.2.1 h p u (fun j => sub _ (HK _ (hh j))) (fun j => base _ (hp j)) ux).bound i |>.property
  have read (a : Fin (n+1) → M.Domain) (ha : ∀ i, M.mem (a i) H) (y : N.Domain) :
      Formula.satisfies (pr_env_l I (R := R) src.1.2.1 a pv y.val
        (fun i => sub _ (HK _ (ha i))) px y.property) φ ↔
      Wt_eval_d I K (Fin.addCases a pv) (St_realize_m I s) y.val := by
    let ρ := pr_env_l I (R := R) src.1.2.1 a pv y.val (fun i => sub _ (HK _ (ha i))) px y.property
    have def₀ : u₀.eval ρ = (⟨u,ux⟩ : N.Domain) := by
      apply Subtype.ext
      simp only [u₀,Definitional.Term.eval,ρ,pr_env_l,Pr_values_l,Fin.lastCases_castSucc,Fin.addCases_right,Fin.lastCases_last,pv]
    have ev := st_term_sat_l I z hw src.1 ⟨u,ux⟩ weak (smem_ext_l I src.1 src.2 tr z.1) s ρ v u₀ x₀ def₀
    exact (pure_raise_sat_l ψ ρ).trans (by
      simpa only [v,x₀,d,Definitional.Term.eval,ρ,pr_env_l,Pr_values_l,Fin.lastCases_castSucc,Fin.lastCases_last] using ev)
  have xx : M.mem x X := tr (b 0) (sub _ (HK _ (hb 0))) x xr
  obtain ⟨y,ya,yb⟩ := st_tail_independent_l z hw ord src tr sub base ux
    measure.ultra measure.nonprincipal measure.complete measure.normal hH ind φ φc h a b p
    hh ha hb hp incH incA incB hA ab (Or.inr ⟨⟨x,xx⟩,xr,(read b hb ⟨x,xx⟩).mpr eval⟩)
  have eq := wt_eval_unique_l I z.1 weak.graph.1 _ _ ((read b hb y).mp yb) eval
  exact ⟨a,early,eq ▸ (read a ha y).mp ya⟩

end YesMetaZFC.SetTheory.Internal
