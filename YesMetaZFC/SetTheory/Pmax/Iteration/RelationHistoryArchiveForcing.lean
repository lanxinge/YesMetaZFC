import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryArchiveFormula
import YesMetaZFC.Model.Forcing.Truth.CountableGeneric
import YesMetaZFC.Model.Forcing.Extension.WeakOperations

/-! # 某个实际非零条件力迫完整坏历史 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Model.Forcing Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

/-- 可数地面上的完整档案公式以实际名字为参数。
    非零条件的力迫逐参数对应实际泛型扩张中的档案存在性。 -/
theorem il_archive_some_forces_l {B R z : M.Domain} (O : Cond_order_d M B R z)
    (enumerate : Nat → M.Domain) (onto : Function.Surjective enumerate)
    (kp : M.Models KP) (sep : Sep_schema_d M)
    (wf : _root_.WellFounded M.mem) (empty : ∃ t, Name_d M B t)
    {n} (ρ : Env M n) (names : ∀ t : Term n, Name_d M B (t.eval ρ))
    (ω P I J E S : Term n) (fixed : List (Fin 22 × Term n))
    (w0 : ω.freeSupport = []) (p0 : P.freeSupport = []) (i0 : I.freeSupport = [])
    (j0 : J.freeSupport = []) (e0 : E.freeSupport = []) (s0 : S.freeSupport = [])
    (slots : ∀ q ∈ fixed, q.2.freeSupport = []) :
    let N := name_domain_l M wf (ground_setlike_l M) B empty
    (∃ p, M.mem p B ∧ p ≠ z ∧ Forces_d M B R z (il_archive_m ω P I J E S fixed) ρ p) ↔
      ∃ U, ∃ g : Generic_d M B R z U,
        let F := ext_structure_l N U
        let K := kpair_interpretation_l F (ext_extensional_l N U)
          (val_pair_l kp wf (ground_setlike_l M) empty g)
        ∃ η : Env F n,
          Val_env_d (E := F) (fun t x => Val_d M B U t x.val) ρ η ∧
          (∃ z, F.mem z (ω.eval η)) ∧
          ∃ typed : ∀ q ∈ fixed, F.mem (q.2.eval η) (E.eval η),
            Il_bad_archive_d K (ω.eval η) (P.eval η) (I.eval η) (J.eval η) (E.eval η) (S.eval η)
              (fixed.attach.map (fun q => (q.val.1,⟨q.val.2.eval η,typed q.val q.property⟩))) := by
  let N := name_domain_l M wf (ground_setlike_l M) B empty
  let φ := il_archive_m ω P I J E S fixed
  have fc := il_archive_closed_l ω P I J E S fixed w0 p0 i0 j0 e0 s0 slots
  refine (countable_some_forces_l O enumerate onto kp sep wf (ground_setlike_l M) empty φ fc ρ names).trans ?_
  constructor
  · rintro ⟨U,g,η,values,h⟩
    let K := kpair_interpretation_l (ext_structure_l N U) (ext_extensional_l N U)
      (val_pair_l kp wf (ground_setlike_l M) empty g)
    exact ⟨U,g,η,values,(il_archive_sat_l (ext_extensional_l N U) K η ω P I J E S fixed).mp h⟩
  · rintro ⟨U,g,η,values,h⟩
    let K := kpair_interpretation_l (ext_structure_l N U) (ext_extensional_l N U)
      (val_pair_l kp wf (ground_setlike_l M) empty g)
    exact ⟨U,g,η,values,(il_archive_sat_l (ext_extensional_l N U) K η ω P I J E S fixed).mpr h⟩

end YesMetaZFC.SetTheory.Pmax
