import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.AtomicTruth

/-! # 正次数商上纯有界公式的真值
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d P i b r n z t h H F B J L Q : M.Domain}
variable {s U G K : M.Domain}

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

/-- 在纯语言的原子上用传递性消去编译产生的外延展开，等号和包含分别
由同一坍塌的相等准则和子集准则计算。 -/
theoremₛ Eu_quot_d.pure_l (hd : φ.IsDelta0) (hc : φ.FreeClosed) :
    Eu_agree_d Z u1 ps η (pr_base_m φ) := by
  induction hd with
  | falsum | truth =>
    simp only [pr_base_m,source_core_l,spred_core_l]
    exact u1.measures.all_l Z u1.source.omega fun _ _ _ _ => Iff.rfl
  | mem s t =>
    obtain ⟨i,rfl⟩ := rt_term_l s hc.1
    obtain ⟨j,rfl⟩ := rt_term_l t hc.2
    simp only [pr_base_m,source_core_l,spred_core_l]
    exact u1.member_l Z val i j
  | @atom n r hr ts =>
    obtainₛ i from rt_term_l (ts 0) (hc 0)
    obtainₛ j from rt_term_l (ts 1) (hc 1)
    haveₛ⟨_,_,oa,lx,old⟩ := u1.order
    have sep := u1.source.separates_l Z u1.measures oa lx old
    have src := pr_base_sat_l I k u1.source.model (ja_value_trans_l K lx) (n := n)
    have dst := pr_base_sat_l I k u1.target u1.collapse.transitive η
    cases r with
    | extensionalEq =>
      have eq (ρ : Env M n) : Formula.satisfies ρ (.atom .extensionalEq hr ts) ↔
          ρ.bound i = ρ.bound j := by
        rw [Formula.satisfies_atom_extensionalEq_iff,hi,hj]
        change (∀ z, M.mem z (ρ.bound i) ↔ M.mem z (ρ.bound j)) ↔ ρ.bound i = ρ.bound j
        balance [Z.1]
      apply u1.atomic_l Z val (.pure (.atom ..)) (pr_base_closed_l _ hc) i j Eq
        (fun ρ => (src ρ _ (.atom ..)).trans (eq _))
      exact (dst _ (.atom ..)).trans ((eq _).trans
        ((u1.raw.equal_l Z u1.source.omega u1.measures sep u1.collapse (val i) (val j)).trans
          (ew_cmp_iff_l true)))
    | subset =>
      have sub (ρ : Env M n) : Formula.satisfies ρ (.atom .subset hr ts) ↔
          M.MemberSubset (ρ.bound i) (ρ.bound j) := by
        rw [Formula.satisfies_atom_subset_iff,hi,hj]
        rfl
      apply u1.atomic_l Z val (.pure (.atom ..)) (pr_base_closed_l _ hc) i j M.MemberSubset
        (fun ρ => (src ρ _ (.atom ..)).trans (sub _))
      exact (dst _ (.atom ..)).trans ((sub _).trans
        (u1.raw.subset_l Z u1.source.omega u1.measures sep u1.collapse (val i) (val j)))
  | neg _ ih =>
    simp only [pr_base_m,source_core_l,spred_core_l]
    exact Ew_big_d.mono_l (ih val hc) fun _ _ h ρ env => not_congr (h ρ env)
  | conj _ _ ih jh | disj _ _ ih jh | imp _ _ ih jh | iff _ _ ih jh =>
    simp only [pr_base_m,source_core_l,spred_core_l]
    have both := Ew_big_d.and_l Z u1.measures u1.source.omega (ih val hc.1) (jh val hc.2)
    refine both.mono_l fun _ _ h ρ env => ?_
    first
    | exact and_congr (h.1 ρ env) (h.2 ρ env)
    | exact or_congr (h.1 ρ env) (h.2 ρ env)
    | exact imp_congr (h.1 ρ env) (h.2 ρ env)
    | exact iff_congr (h.1 ρ env) (h.2 ρ env)
  | existsMem s h ih =>
    obtain ⟨hs,cb⟩ := (Formula.existsMem_freeClosed s _).mp hc
    obtain ⟨i,rfl⟩ := rt_term_l s hs
    simp only [Formula.existsMem,pr_base_m,source_core_l,spred_core_l]
    exact u1.some_l Z val i (.pure h) (pr_base_closed_l _ cb) fun _ _ qx => ih (Fin.cases qx val) cb
  | forallMem s h ih =>
    obtain ⟨hs,cb⟩ := (Formula.forallMem_freeClosed s _).mp hc
    obtain ⟨i,rfl⟩ := rt_term_l s hs
    simp only [Formula.forallMem,pr_base_m,source_core_l,spred_core_l]
    exact u1.all_l Z val i (.pure h) (pr_base_closed_l _ cb) fun _ _ qx => ih (Fin.cases qx val) cb

end YesMetaZFC.SetTheory.LargeCardinal
