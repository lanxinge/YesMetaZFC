import YesMetaZFC.Model.SetTheory.Relations.NumericBitRead
import YesMetaZFC.Model.SetTheory.Relations.NumericRowSlot

/-! # 所选根行的载体与固定参数槽位 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Descriptive InnerModel Internal
universe u
variable {M : Structure.{u}}

private def il_slot_tpl_m {n} (i : Fin (n+1)) (fixed : Bool) : Nr_tpl 4 8 2 where
  guard := .conj (.mem (.bound 1) (.bound 5)) (.conj
    (rd_entry0_m (.bound 0) (.bound 1) (.bound 6)) (.conj
      (nr_slot_m i (.bound 4) (.bound 1) (.bound 2))
      (.neg (Formula.extensionalEq (.bound 3) (if fixed then .bound 2 else .bound 11)))))
  closed := ⟨⟨rfl,rfl⟩,rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,nr_slot_closed_l i _ _ _ rfl rfl rfl,
    (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,by cases fixed <;> rfl⟩⟩
  bounded := .conj (.mem ..) (.conj (rd_entry0_delta_l ..)
    (.conj (nr_slot_delta_l ..) (.neg (.atom ..))))
  tag := fun j => ([7,9] : List (Fin 12)).get j
  key := fun j => ([8,if fixed then 10 else 2] : List (Fin 12)).get j
  value := fun j => ([0,3] : List (Fin 4)).get j

def il_slot_rule_m {n} (i : Fin (n+1)) (fixed : Bool) (ω A k P s z t a one : M.Domain) : Af_rule M :=
  (il_slot_tpl_m i fixed).rule_m A k (fun j => [ω,P,k,s,z,t,a,one].get j)

/-- 同一个查读格式检验两种槽位要求。载体检验读候选编号的位，
    固定参数检验在给定原编号上读匹配值。 -/
theorem il_slot_rule_l (ext : Extensional M) (pair : ∀ x y, ∃ p, KPair_d M p x y)
    {ω A k P I J s z t a one f j p : M.Domain} {n} {e : Rt_env ω n}
    (i : Fin (n+1)) (fixed : Bool)
    (ref : Wc_iso_d I J A k) (iw : M.MemberSubset I ω) (ωA : M.MemberSubset ω A)
    (rows : M.MemberSubset P A) (ff : Fn0_d ω ω f) (pP : M.mem p P)
    (select : Nr_tag_value_d A k f s z j) (jp : Rd_entry_d j p k)
    (ep : Rt_tuple_d (fun l => (e l).val) p)
    (key : ∀ q, KPair_d M q t (if fixed then a else (e i).val) → M.mem q A) :
    ¬ (il_slot_rule_m i fixed ω A k P s z t a one).reject_d f ↔
      Nr_tag_value_d A k f t (if fixed then a else (e i).val) (if fixed then (e i).val else one) := by
  classical
  let args (l : Fin 8) : M.Domain := [ω,P,k,s,z,t,a,one].get l
  let tpl := il_slot_tpl_m i fixed
  have guard (w : Fin 4 → M.Domain) :
      Formula.satisfies (⟨@Fin.addCases 4 8 (fun _ => M.Domain) w args,fun _ => A⟩ : Env M 12) tpl.guard ↔
        M.mem (w 1) P ∧ Rd_entry_d (w 0) (w 1) k ∧
          (∃ v : Rt_env ω n, Rt_tuple_d (fun l => (v l).val) (w 1) ∧ (v i).val = w 2) ∧
          w 3 ≠ (if fixed then w 2 else one) := by
    refine (Formula.satisfies_conj_iff ..).trans (and_congr (Formula.satisfies_mem_iff ..) ?_)
    refine (Formula.satisfies_conj_iff ..).trans (and_congr (rd_entry0_sat_l ext ..) ?_)
    refine (Formula.satisfies_conj_iff ..).trans (and_congr (nr_slot_sat_l ext ..) ?_)
    exact (Formula.satisfies_neg_iff ..).trans (not_congr
      (Formula.satisfies_extensionalEq_iff_eq ext .. |>.trans (by cases fixed <;> rfl)))
  have rule := tpl.rule_l (k := k) ext ωA ff args
  refine ⟨fun ok => ?_,fun yes => ?_⟩
  · obtain ⟨b,l,c,lb⟩ := nr_tag_value_exists_l pair iw ref ff key
    have read : Nr_tag_value_d A k f t (if fixed then a else (e i).val) b := ⟨l,c,lb⟩
    have eq : b = (if fixed then (e i).val else one) := by
      apply Classical.byContradiction
      intro no
      obtain ⟨q,cq,qj⟩ := id select
      let vals : List {u : M.Domain // M.mem u A} :=
        [⟨j,ωA j (ff.bound_l qj).2⟩,⟨p,rows p pP⟩,⟨(e i).val,ωA _ (e i).property⟩,⟨b,ωA b (ff.bound_l lb).2⟩]
      let w : Fin 4 → M.Domain := fun m => (vals.get m).val
      refine (not_congr rule).mp ok ⟨w,fun m => (vals.get m).property,
        (guard w).mpr ⟨pP,jp,⟨e,ep,rfl⟩,no⟩,?_⟩
      intro m
      cases fixed <;> exact Fin.cases select (Fin.cases read (fun m => Fin.elim0 m)) m
    exact eq ▸ read
  · apply (not_congr rule).mpr
    rintro ⟨w,_,h,reads⟩
    obtain ⟨_,jq,⟨v,vq,vx⟩,no⟩ := (guard w).mp h
    have sel : Nr_tag_value_d A k f s z (w 0) := reads 0
    have wj := nr_tag_value_unique_l ext ref ff sel select
    have jq' : Rd_entry_d j (w 1) k := wj ▸ jq
    have wp := ref.function.2.2 j (ref.function.bound_l jp).1 (w 1) (ref.function.bound_l jq').2
      p (ref.function.bound_l jp).2 jq' jp
    have vq' : Rt_tuple_d (fun l => (v l).val) p := wp ▸ vq
    have wx : w 2 = (e i).val := vx.symm.trans (congrArg (fun t : Rt_env ω n => (t i).val) (rt_env_inj_l vq' ep))
    have rb : Nr_tag_value_d A k f t (if fixed then a else w 2) (w 3) := by
      cases fixed <;> exact reads 1
    exact no (nr_tag_value_unique_l ext ref ff rb (wx.symm ▸ yes))

end YesMetaZFC.SetTheory.Pmax
