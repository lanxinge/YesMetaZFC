import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaCompile
import YesMetaZFC.SetTheory.Combinatorics.SequenceTree
import YesMetaZFC.Model.SetTheory.Reflection.SkolemSyntax

/-! # 相对 Σ₁ 式的内部查询

按编译器给出的变量槽构造实际有限赋值。先延拓为完整赋值，再只更新返回值的槽；
其余槽在原程序中逐一保持。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

theorem ra_s1_assign_l (Z : M.Models ZF) {ω H : M.Domain} (hw : M.IsOmega ω) {d}
    (v x : Fin d → M.Domain) (num : ∀ j, Num_d j.val (v j)) (inside : ∀ j, M.mem (x j) H) :
    ∃ b s, Num_d d b ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s b H ∧
      ∀ j, M.PairMember (kp_pair_l (ZF.modelsKP Z)) (v j) (x j) s := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  induction d with
  | zero =>
    obtain_dep ⟨e, he⟩ := KP.exists_empty k
    have h := Structure.IsSequenceOfLength.empty I he
    exact ⟨e, e, he, ⟨h.2.1, h.2.2, fun j hj => (he j hj).elim⟩, fun j => j.elim0⟩
  | succ d ih =>
    obtain_dep ⟨b, s, nb, hs, h⟩ := ih (fun j => v j.castSucc) (fun j => x j.castSucc)
      (fun j => num j.castSucc) (fun j => inside j.castSucc)
    obtain_dep ⟨c, hc⟩ := KP.exists_successor k b
    have ob := hw.members_areOrdinals k b (num_mem_l Z.1 hw nb)
    obtain_dep ⟨t, ht, rows⟩ := Combinatorics.tr_append_l I k ob hc hs (inside (Fin.last d))
    refine ⟨c, t, ⟨b, nb, hc⟩, ht, fun j => ?_⟩
    refine Fin.lastCases ((rows _ _).mpr (.inr ⟨num_unique_l Z.1 (num (Fin.last d)) nb, rfl⟩))
      (fun j => (rows _ _).mpr (.inl (h j))) j

theorem pr_s1_query_l (Z : M.Models ZF) {ω c C A R H u : M.Domain}
    (hw : M.IsOmega ω) (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R) (tr : M.TransitiveSet C)
    (sub : M.MemberSubset H C) (hu : M.mem u H) {d} {p : Formula 1 (d+1)}
    (hp : Pr_sigma1_d p) (cp : p.FreeClosed)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) d)
    (inside : ∀ j, M.mem (ρ.bound j).val H) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ a n F r i b s, Ss1_formula_d I ω a n F r ∧ M.mem i ω ∧ M.mem b ω ∧ M.IsSetFunctionFromTo I s b H ∧
      ∀ x : {y // M.mem y C}, Ssk_wit_d I ω c C u a i s x.val ↔ Formula.satisfies (ρ.push x) p := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let u' : {y // M.mem y C} := ⟨u, sub u hu⟩
  obtain_dep ⟨a, n, F, r, v, ha, num, compile⟩ := pr_s1_code_l I Z hw hp cp
  let x j := ((ρ.push u').bound j).val
  have inside' : ∀ j, M.mem (x j) H := Fin.cases hu inside
  obtain_dep ⟨b, s, nb, fs, arg⟩ := ra_s1_assign_l Z hw v x num inside'
  have bw := num_mem_l Z.1 hw nb
  have iw := num_mem_l Z.1 hw (num 0)
  have ff := fs.mono_target_l I sub
  obtain_dep ⟨f, fill, fn⟩ := senv_fill_exists_l I Z ff u'.property (ω := ω)
  refine ⟨a, n, F, r, v 0, b, s, ha, iw, bw, fs, fun y => ?_⟩
  obtain_dep ⟨g, upd, hg⟩ := senv_update_exists_l I Z fn iw y.property
  have args : ∀ j, M.PairMember I (v j) ((ρ.push y).bound j).val g := by
    refine Fin.cases ((upd.2 _ _).mpr (.inl ⟨rfl, rfl⟩)) (fun j => ?_)
    have vw := num_mem_l Z.1 hw (num j.succ)
    have vb := num_lt_l Z.1 (num j.succ) nb j.succ.isLt
    have ne : v j.succ ≠ v 0 := fun eq => Nat.succ_ne_zero j.val (num_injective_l k (num j.succ) (eq ▸ num 0))
    have hf := (fill.2 _ _).mpr ⟨vw, .inl ⟨vb, arg j.succ⟩⟩
    exact (upd.2 _ _).mpr (.inr ⟨ne, hf⟩)
  exact (ssk_wit_decode_l I Z.1 bw ff fill upd).trans (compile.sat_l I Z ha.1 hs tr hg (ρ.push y) args)

theorem Pr_compile_d.default_read_l (Z : M.Models ZF) {ω c C A R u a n F r b s : M.Domain}
    (hw : M.IsOmega ω) (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R) (tr : M.TransitiveSet C)
    (hu : M.mem u C) {d} {p : Formula 1 (d+2)} {v : Fin (d+2) → M.Domain}
    (compile : Pr_compile_d (kp_pair_l (ZF.modelsKP Z)) ω n F r v p)
    (ha : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r) (num : ∀ j, Num_d j.val (v j))
    (nb : Num_d (d+1) b) (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s b C)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) (d+1))
    (arg : ∀ j : Fin d, Rd_entry_d (v j.succ.castSucc) (ρ.bound j.castSucc).val s)
    (last : (ρ.bound (Fin.last d)).val = u) (y : {t // M.mem t C}) :
    Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c C u a (v 0) s y.val ↔ Formula.satisfies (ρ.push y) p := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have bw := num_mem_l Z.1 hw nb
  have iw := num_mem_l Z.1 hw (num 0)
  obtain_dep ⟨f, fill, ff⟩ := senv_fill_exists_l I Z fn hu (ω := ω)
  obtain_dep ⟨g, upd, gg⟩ := senv_update_exists_l I Z ff iw y.property
  have args (j : Fin (d+2)) : M.PairMember I (v j) ((ρ.push y).bound j).val g := by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · have eq : v (Fin.last (d+1)) = b := num_unique_l Z.1 (num (Fin.last (d+1))) nb
      have ne : b ≠ v 0 := fun eq => Nat.succ_ne_zero d (num_injective_l k nb (eq ▸ num 0))
      have h := (fill.2 b u).mpr ⟨bw, .inr ⟨KP.mem_irrefl_d k b, rfl⟩⟩
      change M.PairMember I (v (Fin.last (d+1))) (ρ.bound (Fin.last d)).val g
      rw [eq, last]
      exact (upd.2 b u).mpr (.inr ⟨ne, h⟩)
    · refine Fin.cases ((upd.2 _ _).mpr (.inl ⟨rfl, rfl⟩)) (fun j => ?_) j
      have jw := num_mem_l Z.1 hw (num j.succ.castSucc)
      have jb := num_lt_l Z.1 (num j.succ.castSucc) nb j.succ.isLt
      have ne : v j.succ.castSucc ≠ v 0 := fun eq =>
        Nat.succ_ne_zero j.val (num_injective_l k (num j.succ.castSucc) (eq ▸ num 0))
      exact (upd.2 _ _).mpr (.inr ⟨ne, (fill.2 _ _).mpr ⟨jw, .inl ⟨jb, arg j⟩⟩⟩)
  exact (ssk_wit_decode_l I Z.1 bw fn fill upd).trans (compile.sat_l I Z ha hs tr gg (ρ.push y) args)

/-- 最后一个参数由默认值提供，因而实际参数列只包含低序数和查询槽。 -/
theorem pr_s1_default_query_l (Z : M.Models ZF) {ω c C A R H u e : M.Domain}
    (hw : M.IsOmega ω) (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R) (tr : M.TransitiveSet C)
    (sub : M.MemberSubset H C) (hu : M.mem u C) (he : M.mem e H) {d} {p : Formula 1 (d+2)}
    (hp : Pr_sigma1_d p) (cp : p.FreeClosed)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) (d+1))
    (inside : ∀ j : Fin d, M.mem (ρ.bound j.castSucc).val H) (last : (ρ.bound (Fin.last d)).val = u) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ a n F r i b s, Ss1_formula_d I ω a n F r ∧ M.mem i ω ∧ M.mem b ω ∧ M.IsSetFunctionFromTo I s b H ∧
      ∀ x : {y // M.mem y C}, Ssk_wit_d I ω c C u a i s x.val ↔ Formula.satisfies (ρ.push x) p := by
  let I := kp_pair_l (ZF.modelsKP Z)
  let e' : {y // M.mem y C} := ⟨e, sub e he⟩
  obtain_dep ⟨a, n, F, r, v, ha, num, compile⟩ := pr_s1_code_l I Z hw hp cp
  let w (j : Fin (d+1)) := v j.castSucc
  let x (j : Fin (d+1)) := ((ρ.push e').bound j.castSucc).val
  have num' (j : Fin (d+1)) : Num_d j.val (w j) := num j.castSucc
  have inside' : ∀ j, M.mem (x j) H := Fin.cases he inside
  obtain_dep ⟨b, s, nb, fs, arg⟩ := ra_s1_assign_l Z hw w x num' inside'
  exact ⟨a, n, F, r, v 0, b, s, ha, num_mem_l Z.1 hw (num 0), num_mem_l Z.1 hw nb, fs,
    compile.default_read_l Z hw hs tr hu ha.1 num nb (fs.mono_target_l I sub) ρ (fun j => arg j.succ) last⟩

end YesMetaZFC.SetTheory.InnerModel
