import YesMetaZFC.Model.SetTheory.Internal.Support
import YesMetaZFC.Model.Forcing.Collapse.WeakFinite
import YesMetaZFC.SetTheory.Definitional.Project.ClosedEnv

/-! # 良基背景中，实际内部程序的原语言还原 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

private theorem wf_omega_numeral_l (kp : M.Models KP) (wf : WellFounded M.mem) {ω : M.Domain} (hw : M.IsOmega ω) :
    ∀ x, M.mem x ω → ∃ k : Nat, Num_d k x := by
  intro x
  induction x using wf.induction with
  | h x ih =>
    intro hx
    rcases wfc_omega_cases_l kp hw x hx with h | ⟨y,hy,succ⟩
    · exact ⟨0,h⟩
    · obtain ⟨k,hk⟩ := ih y succ.predecessor_mem hy
      exact ⟨k+1,y,hk,succ⟩

/-- 每个实际程序在良基背景中还原为一个原公式，所有根与完整赋值共用该公式。
    归纳使用背景的良基性，解码的集合结构无需良基。 -/
theorem sfm_decompile_l (wf : WellFounded M.mem) {ω F n r : M.Domain} (hw : M.IsOmega ω)
    (program : Sfm_d I ω n F) (hr : M.mem r n) :
    ∃ (d : Nat) (v : Fin d → M.Domain) (φ : Formula 1 d),
      Function.Injective v ∧ (∀ i, M.mem (v i) ω) ∧ φ.FreeClosed ∧
      ∀ X R E c f (model : Smdl_d I c X R), Rf_ext_d I X R →
        M.IsFunctionSpace I E ω X → M.mem f E →
        ∀ ρ : Env (smdl_structure_l I (R := R) model.2.1) d,
          (∀ i, M.PairMember I (v i) (ρ.bound i).val f) →
          (Ssat_d I X R E F n r f ↔ Formula.satisfies ρ φ) := by
  classical
  obtain ⟨b,hb,bound⟩ := sbound_exists_l I Z hw program
  obtain ⟨d,hd⟩ := wf_omega_numeral_l K wf hw b hb
  obtain ⟨v,numeral⟩ := Classical.axiomOfChoice (fun i : Fin d => num_exists_l K i.val)
  have inj : Function.Injective v := fun i j eq => Fin.ext (num_injective_l K (numeral i) (eq.symm ▸ numeral j))
  have vw i := num_mem_l Z.1 hw (numeral i)
  have coord a (ha : M.mem a b) : ∃ i, v i = a := by
    obtain ⟨k,hk⟩ := wf_omega_numeral_l K wf hw a (hw.transitive K b hb a ha)
    have kd : k < d := by
      apply Classical.byContradiction
      intro h
      rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt h) with eq | lt
      · exact KP.mem_irrefl_d K b ((num_unique_l Z.1 (eq ▸ hd) hk).symm ▸ ha)
      · exact KP.mem_irrefl_d K b ((hw.members_areOrdinals K b hb).transitive a ha b (num_lt_l Z.1 hd hk lt))
    exact ⟨⟨k,kd⟩,num_unique_l Z.1 (numeral ⟨k,kd⟩) hk⟩
  refine ⟨d,v,?_⟩
  have all (r : M.Domain) (hr : M.mem r n) : ∃ φ : Formula 1 d,
      φ.FreeClosed ∧ ∀ X R E c f (model : Smdl_d I c X R), Rf_ext_d I X R →
        M.IsFunctionSpace I E ω X → M.mem f E →
        ∀ ρ : Env (smdl_structure_l I (R := R) model.2.1) d,
          (∀ i, M.PairMember I (v i) (ρ.bound i).val f) →
          (Ssat_d I X R E F n r f ↔ Formula.satisfies ρ φ) := by
    induction r using wf.induction with
    | h r ih =>
      obtain ⟨a,ra⟩ := (program.2.1.2.2 r).mp hr
      have below x (hx : M.mem x r) := program.2.1.1.transitive r hr x hx
      rcases program.2.2 r a ra with ⟨i,j,op,_,_⟩ | ⟨i,j,op,_,_⟩ | ⟨i,j,op,hi,hj⟩ | ⟨i,j,op,hi,hj⟩
      · obtain ⟨i,rfl⟩ := coord i (bound.operands_l I ra op).1
        obtain ⟨j,rfl⟩ := coord j (bound.operands_l I ra op).2
        refine ⟨.mem (.bound i) (.bound j),⟨rfl,rfl⟩,fun X R E c f model ext space hf ρ p => ?_⟩
        obtain ⟨H,eval⟩ := seval_exists_l I Z X R E F program.2.1.1
        exact ssat_rel_l I Z program eval ra op space hf (p i) (p j)
      · obtain ⟨i,rfl⟩ := coord i (bound.operands_l I ra op).1
        obtain ⟨j,rfl⟩ := coord j (bound.operands_l I ra op).2
        refine ⟨Formula.extensionalEq (.bound i) (.bound j),fun k => Fin.cases rfl (fun j => Fin.cases rfl (fun z => z.elim0) j) k,
          fun X R E c f model ext space hf ρ p => ?_⟩
        obtain ⟨H,eval⟩ := seval_exists_l I Z X R E F program.2.1.1
        have same : (ρ.bound i).val = (ρ.bound j).val ↔ ρ.bound i = ρ.bound j :=
          ⟨fun h => Subtype.ext h,congrArg Subtype.val⟩
        exact (ssat_eq_l I Z program eval ra op space hf (p i) (p j)).trans
          (same.trans (Formula.satisfies_extensionalEq_iff_eq (ext.native_l I model.2.1) ρ (.bound i) (.bound j)).symm)
      · obtain ⟨φ,hφ,read₀⟩ := ih i hi (below i hi)
        obtain ⟨ψ,hψ,read₁⟩ := ih j hj (below j hj)
        refine ⟨.neg (.disj φ ψ),⟨hφ,hψ⟩,fun X R E c f model ext space hf ρ p => ?_⟩
        obtain ⟨H,eval⟩ := seval_exists_l I Z X R E F program.2.1.1
        exact (ssat_nor_l I Z program eval ra op hf).trans
          (not_congr (or_congr (read₀ X R E c f model ext space hf ρ p) (read₁ X R E c f model ext space hf ρ p)))
      · obtain ⟨i,rfl⟩ := coord i (bound.operands_l I ra op).1
        obtain ⟨φ,hφ,read⟩ := ih j hj (below j hj)
        let s (k : Fin d) : Term (d+1) := if k = i then .newest else .bound k.succ
        have hs k : (s k).freeSupport = [] := by simp [s, apply_ite]
        refine ⟨.existsE (φ.bind s),(Definitional.Formula.freeClosed_bind_iff_of_closed s hs φ).mpr hφ,
          fun X R E c f model ext space hf ρ p => ?_⟩
        obtain ⟨H,eval⟩ := seval_exists_l I Z X R E F program.2.1.1
        have fn := (space f).mp hf
        have pull (x : (smdl_structure_l I (R := R) model.2.1).Domain) (g : M.Domain)
            (upd : Senv_update_d I f (v i) x.val g) :
            Ssat_d I X R E F n j g ↔ Formula.satisfies (ρ.push x) (φ.bind s) := by
          rw [Formula.satisfies_bind]
          apply read X R E c g model ext space ((space g).mpr (upd.function_l I fn (vw i) x.property))
          intro k
          by_cases eq : k = i
          · subst k
            simp only [Definitional.Env.substitute,s]
            exact (upd.2 (v i) x.val).mpr (Or.inl ⟨rfl,rfl⟩)
          · simp only [Definitional.Env.substitute,s,if_neg eq]
            exact (upd.2 (v k) (ρ.bound k).val).mpr (Or.inr ⟨fun h => eq (inj h),p k⟩)
        rw [ssat_exists_l I Z program eval ra op hf,Formula.satisfies_exists_iff]
        refine ⟨fun ⟨x,g,hx,upd,truth⟩ => ⟨⟨x,hx⟩,(pull ⟨x,hx⟩ g upd).mp truth⟩,?_⟩
        rintro ⟨x,truth⟩
        obtain ⟨g,upd,_⟩ := senv_update_exists_l I Z fn (vw i) x.property
        exact ⟨x.val,g,x.property,upd,(pull x g upd).mpr truth⟩
  obtain ⟨φ,hφ,decode⟩ := all r hr
  exact ⟨φ,inj,vw,hφ,decode⟩

end YesMetaZFC.SetTheory.Internal
