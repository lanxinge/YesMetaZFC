import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteSpace
import YesMetaZFC.Model.SetTheory.Internal.SmallSkolemSyntax

/-! # 原相对层中的有限真值表

在原程序行号上作内部归纳。较早行的限制已在原层内，故当前行只需对
有限赋值空间作一次有界分离。整张表再由内部有限序列的封闭性取得。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private set_predicate Ra_eval_rows_d / ra_eval_rows_m (C H r) in M :=
  ⟪∀ Y, rd_entry0_sat_l(r, Y, H) → Y ∈ C⟫

/-- 内部有限公式的全部真值行作为实际函数图属于原层。 -/
theorem ja_finite_eval_l (Z : M.Models ZF) {ω A α C Y R b n F E : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (hy : M.mem Y C) (hR : M.mem R C) (hE : M.mem E C)
    (space : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E b Y)
    (hF : Sfm_d (kp_pair_l (ZF.modelsKP Z)) ω n F) (bound : Sbound_d (kp_pair_l (ZF.modelsKP Z)) F b)
    (bw : M.mem b ω) :
    ∃ H, M.mem H C ∧ Seval_d (kp_pair_l (ZF.modelsKP Z)) Y R E F n H := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  let ow := hw.isOrdinal k
  have tr := ja_value_trans_l K hC
  have cl := (ja_value_closed_l K oa hC).1
  obtain_dep ⟨w, hw', nat⟩ := KPi.exists_omega_l K
  have nt a (aw : M.mem a ω) : M.mem a C := ja_natural_mem_l Z hC hy ((nat a).mp ((hw'.eq_l Z.1 hw).symm ▸ aw))
  obtain_dep ⟨H, hH⟩ := seval_exists_l I Z Y R E F hF.2.1.1
  let φ : UnarySchema 2 := { code := closedₛ ra_eval_rows_m (.bound 2) (.bound 1) .newest }
  let ρ : Env M 2 := ⟨Fin.cases H (fun _ => C), fun _ => C⟩
  have sat r : φ.denote ρ r ↔ Ra_eval_rows_d C H r := by
    simp only [φ, schema_read, ra_eval_rows_sat_l Z.1]; rfl
  have row r (hr : M.mem r n) : Ra_eval_rows_d C H r := (sat r).mp (sfm_induction_l I Z hF φ ρ (by
    intro r hr ih
    apply (sat r).mpr
    intro B rB
    obtain_dep ⟨o, ro⟩ := (hF.2.1.2.2 r).mp hr
    obtain_dep ⟨P, cut, dom, read⟩ := seval_unfold_l I Z.1 hF.2.1.2.1 hH ro rB
    have pf := cut.isSetFunction hH.1.2.1
    have into : M.IsSetFunctionFromTo I P r C := ⟨pf, dom, fun j hj => by
      obtain_dep ⟨D, jD⟩ := (dom j).mp hj
      exact ⟨D, (sat j).mp (ih j hj) D ((cut.2 j D).mp jD).2, jD⟩⟩
    have pC := rd_finite_seq_mem_l Z hw cl hy (ow.transitive n hF.1 r hr) into
    obtain_dep ⟨D, dC, ran⟩ := cl.exists_l k .range pC pC pC
    have dP : Fn0_d r D P := fn0_of_function_l k ⟨pf, dom, fun j hj => by
      obtain_dep ⟨B, jB⟩ := (dom j).mp hj
      exact ⟨B, (ran B).mpr ⟨j, jB⟩, jB⟩⟩
    have rows j B (jB : Rd_entry_d j B P) : M.MemberSubset B E := by
      obtain_dep ⟨o, jo⟩ := (hF.2.1.2.2 j).mp (hF.2.1.1.transitive r hr j (dP.bound_l jB).1)
      exact fun f hf => ((seval_row_l I Z hF hH jo ((cut.2 j B).mp jB).2 f).mp hf).1
    have tag : ∃ q : Fin 4, ∃ i j, Sop_d I q.val o i j := by
      rcases hF.2.2 r o ro with ⟨i, j, h, _⟩ | ⟨i, j, h, _⟩ | ⟨i, j, h, _⟩ | ⟨i, j, h, _⟩
      · exact ⟨0, i, j, h⟩
      · exact ⟨1, i, j, h⟩
      · exact ⟨2, i, j, h⟩
      · exact ⟨3, i, j, h⟩
    obtain_dep ⟨q, i, j, op⟩ := tag
    obtain_dep ⟨ib, jb⟩ := bound.operands_l I ro op
    let ψ : Delta0UnarySchema 8 := {
      code := closedₛ fv_arg_m q.val (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4)
        (.bound 3) .newest (.bound 2) (.bound 1)
      delta0 := deltaₛ fv_arg_delta_l .. }
    let σ : Env M 8 := ⟨fun k => [j, i, P, D, E, R, Y, b].get k, fun _ => C⟩
    have par : ∀ k, M.mem (σ.bound k) C := Fin.cases (nt j (ow.transitive b bw j jb)) <|
      Fin.cases (nt i (ow.transitive b bw i ib)) <| Fin.cases pC <| Fin.cases dC <|
        Fin.cases hE <| Fin.cases hR <| Fin.cases hy <| Fin.cases (nt b bw) (fun j => Fin.elim0 j)
    obtain_dep ⟨U, uc, tu, eU⟩ := ja_transitive_enclosure_l Z hC hE
    obtain_dep ⟨V, vc, tv, sub, intoV⟩ := rd_finite_enclosed_l k cl uc tu (List.ofFn σ.bound) (by
      intro a ha
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
      exact ja_transitive_enclosure_l Z hC (par k))
    obtain_dep ⟨B', bc, bspec⟩ := rd_separation_l k cl tr vc tv ψ σ
      (fun k => intoV _ (List.mem_ofFn.mpr ⟨k, rfl⟩)) (sub E eU)
    have args f (hf : M.mem f E) : ψ.toUnarySchema.denote σ f ↔ Snode_d I Y R P o f := by
      have hx : ψ.toUnarySchema.denote σ f ↔ Fv_arg_d q.val b Y R E D P f i j := by
        simp only [ψ, schema_read]
        exact fv_arg_sat_l Z.1 q.val ..
      exact hx.trans ((fv_arg_l k space hf ib dP rows q.val).trans (snode_decode_l I k q op).symm)
    have eq : B' = B := Z.1.eq_of_same_members B' B (fun f => (bspec f).trans
      ((and_congr_right (args f)).trans (read f).symm))
    exact eq ▸ bc) hr)
  have into : M.IsSetFunctionFromTo I H n C := ⟨hH.1.2.1, hH.1.2.2, fun r hr => by
    obtain_dep ⟨B, rB⟩ := (hH.1.2.2 r).mp hr
    exact ⟨B, row r hr B rB, rB⟩⟩
  exact ⟨H, rd_finite_seq_mem_l Z hw cl hy hF.1 into, hH⟩

/-- 有界核验的真值证书可在原层构造，赋值空间是背景中的完整有限函数空间。 -/
theorem ja_fv_eval_l (Z : M.Models ZF) {ω A α C Y R b n L F : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (hy : M.mem Y C) (hR : M.mem R C)
    (program : Fb_program_d (ZF.modelsKP Z) ω b n L F) :
    ∃ E D H, M.mem E C ∧ M.mem D C ∧ M.mem H C ∧
      M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E b Y ∧
      Fv_eval_d (ZF.modelsKP Z) b Y R E n L F D H := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have cl := (ja_value_closed_l (ZF.models_kpi_l Z) oa hC).1
  obtain_dep ⟨E, hE, space⟩ := ja_finite_space_l Z hw oa hC hy program.1
  have ⟨hF, bound⟩ := program.read_l Z hw
  obtain_dep ⟨H, hH, eval⟩ := ja_finite_eval_l Z hw oa hC hy hR hE space hF bound program.1
  obtain_dep ⟨D, dC, ran⟩ := cl.exists_l k .range hH hH hH
  have fn : M.IsSetFunctionFromTo I H n D := ⟨eval.1.2.1, eval.1.2.2, fun r hr => by
    obtain_dep ⟨B, rB⟩ := (eval.1.2.2 r).mp hr
    exact ⟨B, (ran B).mpr ⟨r, rB⟩, rB⟩⟩
  exact ⟨E, D, H, hE, dC, hH, space, fv_eval_of_l Z hw program space eval (fn0_of_function_l k fn)⟩

end YesMetaZFC.SetTheory.InnerModel
