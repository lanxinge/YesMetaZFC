import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryReal
import YesMetaZFC.Model.SetTheory.Relations.NumericCertificate

/-! # 坏历史根检验的逐子式证书 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

/-- 实际根公式成立恰好等价于根行取真并通过全部局部检查。
    真值表和证人图只用旧乘积、配对和有界分离。 -/
theorem il_bad_trace_l (ext : Extensional M) (sep : Sep0_schema_d M)
    (pair : ∀ x y, ∃ p, Pair_d M p x y)
    {ω z D R o : M.Domain} {v : Fin 22 → M.Domain} {X Y : Nat → M.Domain}
    (ord : M.IsOrdinal ω) (zw : M.mem z ω) (grid : Nr_grid_d ω X Y)
    (sub : M.MemberSubset D ω) (oD : M.mem o D) (typed : ∀ i, M.mem (v i) D) :
    Il_bad_number_d (kpair_interpretation_l M ext pair) D R o v ↔
      ∃ (p T : M.Domain) (c : Nr_trace M il_bad_query_m),
        Rt_tuple_d (Fin.lastCases z (Fin.lastCases o v)) p ∧
        c.check_d ω D R X il_bad_query_m T ∧ M.mem p T := by
  let I := kpair_interpretation_l M ext pair
  let e : Rt_env ω 23 := Fin.lastCases ⟨z,zw⟩
    (Fin.lastCases ⟨o,sub o oD⟩ (fun i => ⟨v i,sub (v i) (typed i)⟩))
  have code : (fun i => (e i).val) = Fin.lastCases z (Fin.lastCases o v) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [e,Fin.lastCases_last]
    · simp only [e,Fin.lastCases_castSucc]
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp only [Fin.lastCases_last]
      · simp only [Fin.lastCases_castSucc]
  have eval : (fun i => (e i.castSucc).val) = Fin.lastCases o v := by
    funext i
    exact (congrFun code i.castSucc).trans (Fin.lastCases_castSucc i)
  have root : nr_eval_d ω D R il_bad_query_m e ↔ Il_bad_number_d I D R o v := by
    unfold nr_eval_d
    rw [eval]
    exact il_bad_query_l I sub
  constructor
  · intro h
    obtain ⟨p,_,ep⟩ := grid.row_exists_l I.total e
    obtain ⟨T,t⟩ := nr_truth_table_l ext sep grid il_bad_query_m
    obtain ⟨c,hc⟩ := nr_trace_exists_l ext sep I.total ord zw grid il_bad_query_m t
    exact ⟨p,T,c,code ▸ ep,hc,(t.read_l e ep).mpr (root.mpr h)⟩
  · rintro ⟨p,T,c,ep,hc,pt⟩
    exact root.mp ((nr_trace_read_l I.total grid il_bad_query_m hc e (code.symm ▸ ep)).mp pt)

end YesMetaZFC.SetTheory.Pmax
