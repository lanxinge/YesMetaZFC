import YesMetaZFC.Model.Forcing.Boolean.RegularAlgebra
import YesMetaZFC.Model.Forcing.Names.ActualValuation

/-! # 平凡布尔力迫

单点条件序的正则开完备化给出实际二元代数。唯一正条件的泛型扩张
沿规范名称与地模型同构，证明使用模型内部的名称归纳。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u
variable {M : Structure.{u}}

theorem trivial_cba_l (hZF : M.Models ZF) : ∃ B R z p,
    BooleanZF.Cba_d (kp_pair_l (ZF.modelsKP hZF)) B R z ∧
    M.mem p B ∧ p ≠ z ∧ ∀ q, M.mem q B → q ≠ z → q = p := by
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  obtain_dep ⟨e, he⟩ := KP.exists_empty hKP
  obtain_dep ⟨a, ha⟩ := KP.exists_singleton hKP e
  have nea : a ≠ e := fun h => he e (h ▸ (ha e).mpr rfl)
  obtain_dep ⟨P, hP⟩ := KP.exists_singleton hKP a
  obtain_dep ⟨R, hR⟩ := KP.kprod_exists_l hKP P P
  have O : Cond_order_d M P R e := {
    refl := fun q hq => by
      obtain_dep ⟨b, hb⟩ := I.total q q
      exact ⟨b, hb, (hR b).mpr ⟨q, hq, q, hq, hb⟩⟩
    trans := fun q _ s hq _ hs _ _ => by
      obtain_dep ⟨b, hb⟩ := I.total q s
      exact ⟨b, hb, (hR b).mpr ⟨q, hq, s, hs, hb⟩⟩
    zero := fun q _ h => by
      obtain_dep ⟨b, hb, br⟩ := h
      obtain_dep ⟨x, hx, y, hy, hxy⟩ := (hR b).mp br
      exact (nea (((hP y).mp hy).symm.trans (I.injective hxy hb).2)).elim }
  obtain_dep ⟨B, S, z, members, hz, _, complete⟩ := ropen_completion_l hZF O
  have hpos q (hq : M.mem q P) : q ≠ e := fun h => nea (((hP q).mp hq).symm.trans h)
  have top : M.mem P B := (members P).mpr
    ⟨fun q hq => ⟨hq, hpos q hq⟩, fun _ _ _ hq _ => hq.1, fun _ hq _ _ => hq⟩
  have ap := (hP a).mpr rfl
  refine_pack ⟨B, S, z, P, complete, top, fun eq => hz a (eq ▸ ap), ?_⟩
  intro q hq nz
  have inc := ((members q).mp hq).1
  have aq : M.mem a q := by
    apply Classical.byContradiction
    intro no
    apply nz
    exact hZF.1.eq_of_same_members q z (fun b => iff_of_false
      (fun hb => no (((hP b).mp (inc b hb).1) ▸ hb)) (hz b))
  exact hZF.1.eq_of_same_members q P (fun b => ⟨fun hb => (inc b hb).1, fun hb => ((hP b).mp hb).symm ▸ aq⟩)

theorem trivial_generic_l {B R z p : M.Domain} (O : Cond_order_d M B R z)
    (hp : M.mem p B) (hn : p ≠ z) (only : ∀ q, M.mem q B → q ≠ z → q = p) :
    Generic_d M B R z (· = p) where
  proper q h := h.symm ▸ ⟨hp, hn⟩
  inhabited := ⟨p, rfl⟩
  upward q r h hr hqr := only r hr (fun eq => hn (O.zero p hp (h ▸ eq ▸ hqr)))
  directed q r h k := ⟨p, rfl, h.symm ▸ O.refl p hp, k.symm ▸ O.refl p hp⟩
  meets q h D dense := by
    obtain_dep ⟨r, hr, hd⟩ := dense p (h.symm ▸ below_refl_l O hp hn)
    exact ⟨r, only r hr.1 hr.2.1, hd⟩

private set_predicate Tr_eval_d / tr_eval_m (B R z p S F t) in M :=
  ⟪t ∈ S → ∀ x, rd_entry0_sat_l(t, x, F) → ∃ s,
    check_sat_l(p, x, s) ∧ eq_force_sat_l(B, R, z, p, t, s)⟫

/-- 单点泛型的每个名字值均来自规范地模型嵌入。 -/
theorem trivial_check_onto_l {B R z p : M.Domain} (O : Cond_order_d M B R z) (hZF : M.Models ZF)
    (hG : Generic_d M B R z (· = p))
    (j : M.Domain → (extension_l M hZF B R z (· = p)).Domain)
    (check : ∀ a t, Check_d M p a t → Qval_d M B R z (· = p) t (j a))
    (full : ∀ a y, (extension_l M hZF B R z (· = p)).mem y (j a) ↔ ∃ x, M.mem x a ∧ j x = y) :
    Function.Surjective j := by
  have hp := (hG.proper p rfl).1
  intro y
  obtain_dep ⟨t, ⟨S, tS, support⟩, ht⟩ := value_name_l y
  obtain_dep ⟨H, hH⟩ := KP.exists_singleton (ZF.modelsKP hZF) p
  obtain_dep ⟨A, V, F, edges, eval⟩ := nv_eval_exists_l hZF H S
  let ρ : Env M 6 := ⟨fun i => [B, R, z, p, S, F].get i, fun _ => p⟩
  let φ : UnarySchema 6 := {
    code := closedₛ tr_eval_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest }
  have read u : φ.denote ρ u ↔ Tr_eval_d B R z p S F u := readₛ tr_eval_sat_l (hE := hZF.1) ..
  have step (u : M.Domain) (ih : ∀ v b, Entry_d M v b u → Tr_eval_d B R z p S F v) :
      Tr_eval_d B R z p S F u := by
    intro uS x ux
    obtain_dep ⟨s, hs, _, _⟩ := zf_check_l M hZF hp x
    obtain_dep ⟨v, uv⟩ := name_value_l (R := R) (z := z) (U := (· = p)) ⟨S, uS, support⟩
    have graph := (eval.graph_l.2 u x ux).2.2
    have same {a w b} (au : Entry_d M a p u) (aS : M.mem a S) (ab : Rd_entry_d a b F)
        (av : Qval_d M B R z (· = p) a w) : w = j b := by
      obtain_dep ⟨k, ck, h⟩ := ih a p au aS b ab
      exact (qval_eq_l O hZF hG av (check b k ck)).mp ⟨p, rfl, h⟩
    have eq : v = j x := (extension_ext_l O hZF hG).eq_of_same_members v (j x) (fun w => by
      rw [full x w]
      constructor
      · intro hw
        obtain_dep ⟨a, b, au, hb, aw⟩ := (qval_mem_l O hZF hG uv).mp hw
        have eb : b = p := hb
        subst b
        have aS := (supp_entry_l M support uS au).1
        obtain_dep ⟨k, _, ak⟩ := eval.function.2.1 a aS
        have edge := (edges.read a u).mpr ⟨aS, uS, p, (hH p).mpr rfl, au⟩
        exact ⟨k, (graph k).mpr ⟨a, aS, edge, ak⟩, (same au aS ak aw).symm⟩
      · rintro ⟨k, hk, rfl⟩
        obtain_dep ⟨a, aS, edge, ak⟩ := (graph k).mp hk
        obtain_dep ⟨_, _, b, hb, au⟩ := (edges.read a u).mp edge
        have eb := (hH b).mp hb
        subst b
        obtain_dep ⟨w, aw⟩ := name_value_l (R := R) (z := z) (U := (· = p)) ⟨S, aS, support⟩
        exact (qval_mem_l O hZF hG uv).mpr ⟨a, p, au, rfl, same au aS ak aw ▸ aw⟩)
    obtain_dep ⟨b, hb, hf⟩ := (qval_eq_l O hZF hG uv (check x s hs)).mpr eq
    exact ⟨s, hs, (show b = p from hb) ▸ hf⟩
  have all := entry_ind_l (check_ind_l M hZF) φ ρ (fun a ih =>
    (read a).mpr (step a (fun b p hb => (read b).mp (ih b p hb))))
  obtain_dep ⟨x, _, tx⟩ := eval.function.2.1 t tS
  obtain_dep ⟨s, hs, hf⟩ := (read t).mp (all t) tS x tx
  exact ⟨x, ((qval_eq_l O hZF hG ht (check x s hs)).mp ⟨p, rfl, hf⟩).symm⟩

end YesMetaZFC.Model.Forcing.Internal
