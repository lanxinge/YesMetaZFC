import YesMetaZFC.Model.SetTheory.Relations.NumericBitRead

/-! # 由实数中的单个指针选择实际根行 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Descriptive InnerModel Internal
universe u
variable {M : Structure.{u}}

private set_predicate Il_root_missing_d / il_root_missing_m (P k j) in M :=
  ⟪¬ (∃ p ∈ P, rd_entry0_sat_l(j,p,k))⟫

variable (ext : Extensional M) in
private set_predicate Il_root_false_d / il_root_false_m (P k one j p b) in M using ext :=
  ⟪p ∈ P ∧ rd_entry0_sat_l(j,p,k) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(b,one)⟫

private def il_root_missing_tpl_m : Nr_tpl 1 4 1 where
  guard := il_root_missing_m (.bound 1) (.bound 2) (.bound 0)
  closed := il_root_missing_m_freeClosed _ _ _ rfl rfl rfl
  bounded := .neg (.existsMem _ (rd_entry0_delta_l ..))
  tag := fun _ => 3
  key := fun _ => 4
  value := fun _ => 0

private def il_root_false_tpl_m : Nr_tpl 3 6 2 where
  guard := il_root_false_m (.bound 3) (.bound 4) (.bound 8) (.bound 0) (.bound 1) (.bound 2)
  closed := il_root_false_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
  bounded := .conj (.mem ..) (.conj (rd_entry0_delta_l ..) (.neg (.atom ..)))
  tag := fun i => ([5,7] : List (Fin 9)).get i
  key := fun i => ([6,1] : List (Fin 9)).get i
  value := fun i => ([0,2] : List (Fin 3)).get i

def il_root_rules_m (A k P s z t one : M.Domain) : List (Af_rule M) :=
  [il_root_missing_tpl_m.rule_m A k (fun i => [P,k,s,z].get i),
    il_root_false_tpl_m.rule_m A k (fun i => [P,k,s,z,t,one].get i)]

/-- 指针必须读到共同编号中的一行，且该行通过根公式。 -/
theorem il_root_rules_l (ext : Extensional M) (pair : ∀ x y, ∃ p, KPair_d M p x y)
    {ω A k I J P s z t one f : M.Domain}
    (ref : Wc_iso_d I J A k) (iw : M.MemberSubset I ω) (ωA : M.MemberSubset ω A)
    (rows : M.MemberSubset P A) (ff : Fn0_d ω ω f)
    (key : ∀ r, KPair_d M r s z → M.mem r A)
    (rootKey : ∀ p r, M.mem p P → KPair_d M r t p → M.mem r A) :
    (∀ r ∈ il_root_rules_m A k P s z t one, ¬ r.reject_d f) ↔
      ∃ j p, Nr_tag_value_d A k f s z j ∧ M.mem p P ∧ Rd_entry_d j p k ∧ Nr_tag_value_d A k f t p one := by
  classical
  let a (i : Fin 4) : M.Domain := [P,k,s,z].get i
  let b (i : Fin 6) : M.Domain := [P,k,s,z,t,one].get i
  have guard₀ (v : Fin 1 → M.Domain) :
      Formula.satisfies (⟨@Fin.addCases 1 4 (fun _ => M.Domain) v a,fun _ => A⟩ : Env M 5)
        il_root_missing_tpl_m.guard ↔ Il_root_missing_d P k (v 0) :=
    il_root_missing_sat_l ext _ (.bound 1) (.bound 2) (.bound 0)
  have guard₁ (v : Fin 3 → M.Domain) :
      Formula.satisfies (⟨@Fin.addCases 3 6 (fun _ => M.Domain) v b,fun _ => A⟩ : Env M 9)
        il_root_false_tpl_m.guard ↔ Il_root_false_d P k one (v 0) (v 1) (v 2) :=
    il_root_false_sat_l ext _ (.bound 3) (.bound 4) (.bound 8) (.bound 0) (.bound 1) (.bound 2)
  have r₀ := il_root_missing_tpl_m.rule_l (k := k) ext ωA ff a
  have r₁ := il_root_false_tpl_m.rule_l (k := k) ext ωA ff b
  constructor
  · intro ok
    obtain ⟨j,i,ci,ij⟩ := nr_tag_value_exists_l pair iw ref ff key
    have read : Nr_tag_value_d A k f s z j := ⟨i,ci,ij⟩
    have jA := ωA j (ff.bound_l ij).2
    have existsRow : ∃ p, M.mem p P ∧ Rd_entry_d j p k := by
      apply Classical.byContradiction
      intro no
      exact (not_congr r₀).mp (ok _ (.head _))
        ⟨fun _ => j,fun _ => jA,(guard₀ _).mpr no,fun _ => read⟩
    obtain ⟨p,pP,jp⟩ := existsRow
    obtain ⟨d,l,cl,ld⟩ := nr_tag_value_exists_l pair iw ref ff (rootKey p · pP)
    have readRoot : Nr_tag_value_d A k f t p d := ⟨l,cl,ld⟩
    have eq : d = one := by
      apply Classical.byContradiction
      intro no
      let vals : List {u : M.Domain // M.mem u A} := [⟨j,jA⟩,⟨p,rows p pP⟩,⟨d,ωA d (ff.bound_l ld).2⟩]
      let w : Fin 3 → M.Domain := fun n => (vals.get n).val
      exact (not_congr r₁).mp (ok _ (.tail _ (.head _)))
        ⟨w,fun n => (vals.get n).property,(guard₁ w).mpr ⟨pP,jp,no⟩,
          fun n => Fin.cases read (Fin.cases readRoot (fun n => Fin.elim0 n)) n⟩
    exact ⟨j,p,read,pP,jp,eq ▸ readRoot⟩
  · rintro ⟨j,p,read,pP,jp,truth⟩ r hr
    rcases List.mem_cons.mp hr with eq | hr
    · subst r
      apply (not_congr r₀).mpr
      rintro ⟨v,_,h,c⟩
      have eq := nr_tag_value_unique_l ext ref ff (c 0) read
      exact (guard₀ v).mp h ⟨p,pP,eq.symm ▸ jp⟩
    · have eq := List.mem_singleton.mp hr
      subst r
      apply (not_congr r₁).mpr
      rintro ⟨v,_,h,c⟩
      obtain ⟨_,iq,no⟩ := (guard₁ v).mp h
      have eq : v 0 = j := nr_tag_value_unique_l ext ref ff (c 0) read
      have jq : Rd_entry_d j (v 1) k := eq ▸ iq
      have same := ref.function.2.2 j (ref.function.bound_l jp).1 (v 1) (ref.function.bound_l jq).2
        p (ref.function.bound_l jp).2 jq jp
      have bit : Nr_tag_value_d A k f t (v 1) (v 2) := c 1
      exact no (nr_tag_value_unique_l ext ref ff (same ▸ bit) truth)

end YesMetaZFC.SetTheory.Pmax
