import YesMetaZFC.Model.SetTheory.Multiverse.ClassCollapse
import YesMetaZFC.Model.Forcing.Check.SupportBound

/-! # 泛型函数在一个地集合上的限制

整个类泛型函数不必有集合名称。对一个地集合 A，只需使用 ω × A 中的单点条件，
即可给限制图构造一个真正的地名称。
-/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project InnerModel Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

variable (E : Extensional M) in
private set_predicate Mv_collapse_row_d / mv_collapse_row_m (b t z) in M using E :=
  ⟪∃ s p, check_sat_l(b,t,s) ∧ Formula.satisfies_isSingleton_iff(p,t) ∧ kpair_sat_l(z,s,p)⟫

theorem mv_collapse_name_l (Z : M.Models ZF) {w b : M.Domain} (hw : M.IsOmega w)
    (hb : ∀ t, ¬ M.mem t b) (A : M.Domain) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ B τ, M.mem b B ∧ Name_d M B τ ∧ (∀ p, M.mem p B → Mv_collapse_cond_d I p) ∧
      ∀ s p, Entry_d M s p τ ↔
        ∃ i a t, M.mem i w ∧ M.mem a A ∧ I.Codes t i a ∧
          Check_d M b t s ∧ M.IsSingletonOf p t := by
  let K := ZF.modelsKP Z
  let I := kp_pair_l K
  obtain ⟨X,hX⟩ := ZF.exists_cartesianProduct Z I w A
  obtain ⟨P,hP⟩ := ZF.exists_powerSet Z X
  let η : Env M 0 := ⟨Fin.elim0,fun _ => b⟩
  let ψ : UnarySchema 0 := {code := closedₛ mv_collapse_cond_m (𝒞 := kpair_convention_l) .newest}
  obtain ⟨B,hB⟩ := ZF.separation_exists_d Z ψ η P
  have cond p : M.mem p B ↔ M.MemberSubset p X ∧ Mv_collapse_cond_d I p :=
    (hB p).trans (and_congr (hP p) (readₛ mv_collapse_cond_sat_l I Z.1 ..))
  have bB := (cond b).mpr ⟨fun t ht => (hb t ht).elim,mv_collapse_empty_l K hw hb⟩
  have cell t (ht : M.mem t X) p (s : M.IsSingletonOf p t) : M.mem p B := by
    obtain_dep ⟨i,hi,a,_,it⟩ := (hX t).mp ht
    exact (cond p).mpr ⟨fun c hc => ((s c).mp hc).symm ▸ ht,(mv_collapse_cell_l K hw hi it s).1⟩
  let ρ : Env M 1 := ⟨fun _ => b,fun _ => b⟩
  let φ : BinarySchema 1 := {code := closedₛ mv_collapse_row_m (.bound 2) (.bound 1) .newest}
  have read t z : φ.denote ρ t z ↔ Mv_collapse_row_d (M := M) b t z :=
    readₛ mv_collapse_row_sat_l Z.1 ..
  obtain ⟨τ,ht⟩ := ZF.exists_functionalImage Z φ ρ X (fun t _ => by
    obtain_dep ⟨s,cs,_,_⟩ := zf_check_l M Z bB t
    obtain ⟨p,sp⟩ := KP.exists_singleton K t
    obtain ⟨z,sz⟩ := I.total s p
    exact ⟨z,(read t z).mpr ⟨s,p,cs,sp,sz⟩⟩) (fun t z z' h h' => by
    obtain_dep ⟨s,p,cs,sp,sz⟩ := (read t z).mp h
    obtain_dep ⟨s',p',cs',sp',sz'⟩ := (read t z').mp h'
    have hs := check_unique_l M Z.1 (check_ind_l M Z) b t s s' cs cs'
    have hp := sp.eq Z.1 sp'
    exact I.unique sz (hs.symm ▸ hp.symm ▸ sz'))
  have row z : M.mem z τ ↔ ∃ t, M.mem t X ∧ ∃ s p,
      Check_d M b t s ∧ M.IsSingletonOf p t ∧ I.Codes z s p :=
    (ht z).trans (exists_congr fun t => and_congr_right fun _ => read t z)
  have name : Name_d M B τ := by
    apply (name_unfold_l M (name_ops_l M Z) B τ).mpr
    intro z hz
    obtain_dep ⟨t,tx,s,p,cs,sp,sz⟩ := (row z).mp hz
    exact ⟨s,p,sz,cell t tx p sp,check_name_l M (check_range_l M Z) bB cs⟩
  refine_pack ⟨B,τ,bB,name,fun p hp => ((cond p).mp hp).2,fun s p => ?_⟩
  constructor
  · rintro ⟨z,sz,hz⟩
    obtain_dep ⟨t,tx,s',p',cs,sp,sz'⟩ := (row z).mp hz
    obtain ⟨rfl,rfl⟩ := I.injective sz sz'
    obtain_dep ⟨i,hi,a,ha,it⟩ := (hX t).mp tx
    exact_pack ⟨i,a,t,hi,ha,it,cs,sp⟩
  · rintro ⟨i,a,t,hi,ha,it,cs,sp⟩
    obtain ⟨z,sz⟩ := I.total s p
    exact ⟨z,sz,(row z).mpr ⟨t,(hX t).mpr ⟨i,hi,a,ha,it⟩,s,p,cs,sp,sz⟩⟩

end YesMetaZFC.SetTheory.Multiverse
