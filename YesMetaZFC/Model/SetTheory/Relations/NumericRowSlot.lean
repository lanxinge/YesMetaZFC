import YesMetaZFC.Model.SetTheory.Relations.NumericRows

/-! # 实际数字元组的定槽读取 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

private noncomputable def nr_slot_var_m (d n : Nat) (i : Fin (n+1)) : Term (d+(n+1)) :=
  .bound (i.castAdd d |>.cast (Nat.add_comm _ _))

noncomputable def nr_slot_m {d n} (i : Fin (n+1)) (ω p x : Term d) : Formula 1 d :=
  rt_bexists_m (n+1) ω (.conj (rt_tuple0_m (nr_slot_var_m d n) (rt_lift_m (n+1) p))
    (Formula.extensionalEq (nr_slot_var_m d n i) (rt_lift_m (n+1) x)))

theorem nr_slot_closed_l {d n} (i : Fin (n+1)) (ω p x : Term d)
    (hw : ω.freeSupport = []) (hp : p.freeSupport = []) (hx : x.freeSupport = []) :
    (nr_slot_m i ω p x).FreeClosed :=
  rt_bexists_closed_l _ _ hw ⟨rt_tuple0_closed_l _ _ (fun _ => rfl) (by simpa [rt_lift_m] using hp),
    (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,by simpa [rt_lift_m] using hx⟩⟩

theorem nr_slot_delta_l {d n} (i : Fin (n+1)) (ω p x : Term d) :
    (nr_slot_m i ω p x).IsDelta0 :=
  rt_bexists_delta_l _ (.conj (rt_tuple0_delta_l ..) (.atom ..))

theorem nr_slot_sat_l (ext : Extensional M) {d n} (ρ : Env M d) (i : Fin (n+1)) (ω p x : Term d) :
    Formula.satisfies ρ (nr_slot_m i ω p x) ↔ ∃ e : Rt_env (ω.eval ρ) n,
      Rt_tuple_d (fun j => (e j).val) (p.eval ρ) ∧ (e i).val = x.eval ρ := by
  refine (rt_bexists_sat_l ρ ω _).trans ?_
  have slot (a : Fin (n+1) → M.Domain) (j : Fin (n+1)) :
      (nr_slot_var_m d n j).eval (rt_push_d ρ (n+1) a) = a j := rt_push_new_l ρ a j
  have read (a : Fin (n+1) → M.Domain) :
      Formula.satisfies (rt_push_d ρ (n+1) a)
        (.conj (rt_tuple0_m (nr_slot_var_m d n) (rt_lift_m (n+1) p))
          (Formula.extensionalEq (nr_slot_var_m d n i) (rt_lift_m (n+1) x))) ↔
      Rt_tuple_d a (p.eval ρ) ∧ a i = x.eval ρ := by
    refine (Formula.satisfies_conj_iff ..).trans (and_congr ?_ ?_)
    · exact (rt_tuple0_sat_l ext ..).trans (by simp only [slot,rt_lift_eval_l])
    · exact (Formula.satisfies_extensionalEq_iff_eq ext ..).trans (by simp only [slot,rt_lift_eval_l])
  exact ⟨fun ⟨a,aw,h⟩ => ⟨fun j => ⟨a j,aw j⟩,(read a).mp h⟩,
    fun ⟨e,h⟩ => ⟨fun j => (e j).val,fun j => (e j).property,(read _).mpr h⟩⟩

end YesMetaZFC.SetTheory.Internal
