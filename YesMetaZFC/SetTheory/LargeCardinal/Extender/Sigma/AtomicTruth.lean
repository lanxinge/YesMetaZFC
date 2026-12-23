import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Existential

/-! # 正次数商的谓词原子和有界量词
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d P i x a b h H F q B J L Q U : M.Domain}
variable {G K : M.Domain}

variable {kind : Ru_kind M}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

variable (u1 : Eu_quot_d k ω c X B R d H P L F G Q Y J b U S kind)
local_alias "M₁" => smdl_structure_l I (R := R) u1.source.model.1.2.1
local_alias "M₂" => smdl_structure_l I (R := S) u1.target.1.2.1
variable {l : Nat} {ps : Fin l → M.Domain} {η : Env M₂ l} {φ : Formula 1 l}
variable (val : ∀ i, Rd_entry_d (ps i) (η.bound i).val J)
include Z u1 val

theoremₛ Eu_quot_d.member_l (i j : Fin l) :
    Eu_agree_d Z u1 ps η (pr_mem_m (.bound i) (.bound j)) := by
  haveₛ⟨_,_,oa,lx,old⟩ := u1.order
  have sep := u1.source.separates_l Z u1.measures oa lx old
  apply u1.atomic_l Z val (.member ..) (pr_mem_closed_l _ _ rfl rfl) i j M.mem
    (fun ρ => pr_mem_sat_l I k u1.source.model ρ ..)
  exact (pr_mem_sat_l I k u1.target η _ _).trans
    ((u1.raw.member_l Z u1.source.omega u1.measures sep u1.collapse (val i) (val j)).trans
      (ew_cmp_iff_l false))

theoremₛ Eu_quot_d.predicate_l (i : Fin l) :
    Eu_agree_d Z u1 ps η (.mem (.bound i) (.bound i)) := by
  apply u1.atomic_l Z val (.predicate (.bound i)) ⟨rfl,rfl⟩ i i (fun x _ => M.mem x B)
    (fun ρ => (Formula.satisfies_mem_iff ..).trans (spred_read_l I k u1.source.model (ρ.bound i).val (ρ.bound i).val).1)
  refine (Formula.satisfies_mem_iff ..).trans ((spred_read_l I k u1.target (η.bound i).val (η.bound i).val).1.trans
    ((u1.marks _ _ (val i)).trans (eu_mark_iff_l.trans ?_)))
  exact ⟨fun h => h.mono_l fun _ _ hit x _ a _ => hit x a,
    fun h => h.mono_l fun _ _ hit x a => hit x x a a⟩

theoremₛ Eu_quot_d.some_l {ψ : Formula 1 (l+1)} (i : Fin l) (pr : Pr_delta_d ψ) (cl : ψ.FreeClosed)
    (ih : ∀ q, ∀ x : M₂.Domain, Rd_entry_d q x.val J →
      Eu_agree_d Z u1 (Fin.cases q ps) (η.push x) ψ) :
    Eu_agree_d Z u1 ps η (pr_some_m (.bound i) ψ) := by
  apply u1.exists_l Z val (.bounded (.conj (.member .newest (.bound i.succ)) pr)) ⟨pr_mem_closed_l _ _ rfl rfl,cl⟩
  intro q x qx
  have vals : ∀ j, Rd_entry_d ((Fin.cases q ps : Fin (l+1) → M.Domain) j)
      ((η.push x).bound j).val J := Fin.cases qx val
  have mem := u1.member_l Z vals 0 i.succ
  have both := Ew_big_d.and_l Z u1.measures u1.source.omega mem (ih q x qx)
  exact both.mono_l fun _ _ h ρ env => and_congr (h.1 ρ env) (h.2 ρ env)

theoremₛ Eu_quot_d.all_l {ψ : Formula 1 (l+1)} (i : Fin l) (pr : Pr_delta_d ψ) (cl : ψ.FreeClosed)
    (ih : ∀ q, ∀ x : M₂.Domain, Rd_entry_d q x.val J →
      Eu_agree_d Z u1 (Fin.cases q ps) (η.push x) ψ) :
    Eu_agree_d Z u1 ps η (pr_all_m (.bound i) ψ) := by
  have neg := u1.some_l Z val i (.neg pr) cl fun q x qx =>
    Ew_big_d.mono_l (ih q x qx) fun _ _ h ρ env => not_congr (h ρ env)
  refine Ew_big_d.mono_l neg fun _ _ h ρ env => ?_
  have eq := not_congr (h ρ env)
  simpa only [pr_some_m,pr_all_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,Formula.satisfies_neg_iff,
    not_exists,not_and,Classical.not_not] using eq

end YesMetaZFC.SetTheory.LargeCardinal
