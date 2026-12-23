import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformSingleValue
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformFiniteSupport
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeSpan

/-! # 低级单值名字的可定义性
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R P x y a A n z h D p v α η B ρ θ K : M.Domain}
variable {l : M.Domain}

/-- P 在指定参数下把 z 作为唯一值，且自身是投射界内的有限支持。 -/
def Rp_denotes_d (l : M.Models KP) (ω ρ : M.Domain) (hs : Spred_d (kp_pair_l l) c X B R)
    (g : Ru_kind M) (p P z : M.Domain) : Prop :=
  Finite_d (kp_pair_l l) ω P ∧ M.MemberSubset P ρ ∧
    ∀ y, M.mem y X → (Rp_value_d l hs g p P y ↔ y = z)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ht : Ra_height_d θ X) (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
    (layer : Rg_level_d k ω c X θ n D ρ)
include Z ht hs

/-- 投射为全高度时，参数集有界的要求改为每个成员都是序数。 -/
private theoremₛ rk_bound_l (tr : M.TransitiveSet X) (lev : Rth_level_d k ω c X θ n D ρ) :
    Rs_def_d hs (n := 1) (fun v => M.MemberSubset (v 0) ρ) := by
  rcases lev.unfold_l.2.1.1 with eq | ⟨rt,_⟩
  · subst ρ
    haveₛ⟨x,xx⟩ := hs.1.2.1
    have ord : Rs_def_d hs (n := 1) (fun v => ∀ a, M.mem a (v 0) → M.IsOrdinal a) := by
      refine rs_delta_l Z hs tr envₛ[x] (by rowₛ)
        (set! (P _) ⟪∀ a ∈ P, ⌜KP.ord0_m⌝ₚ(a)⟫)
        (.forallMem _ (KP.ord0_delta_l ..)) (by closedₛ) ?_
      intro η
      simp only [Formula.satisfies_forallMem_iff,KP.ord0_sat_l k]
      rfl
    exact ord.congr_l fun v inside =>
      ⟨fun h a av => (ht _).mpr ⟨tr _ (inside 0) _ av,h a av⟩,fun h a av => ((ht _).mp (h _ av)).2⟩
  have rx := ((ht _).mp rt).1
  exact rs_delta_l Z hs tr envₛ[ρ] (by rowₛ) (set! (P ρ) ⟪P ⊆ ρ⟫)
    (.atom ..) (by closedₛ) (fun _ => Formula.satisfies_subset_iff ..)

include hw oa lx cl layer

/-- 在给定行的下一次查询内选名字，任意更高次数也可以直接调用。 -/
theoremₛ Rk_prev_d.label_l {g : Ru_kind M} (prior : Rk_prev_d k ω c X θ D g)
    (px : M.mem p X) :
    Rg_def_d hs D ρ (n := 2) (fun v => Rp_denotes_d k ω ρ hs g p (v 0) (v 1)) := by
  have tr := ja_value_trans_l K lx
  haveₛ⟨φ,pr,hc,read⟩ := rk_finite_formula_l Z hw
  have fin : Rs_def_d hs (n := 1) (fun v => Finite_d I ω (v 0)) := by
    refine (rs_sat_def_l hs pr hc).congr_l fun v inside => ?_
    have eq : (fun _ : Fin 1 => v 0) = v := by rowₛ
    exact (congrArg (Rs_sat_d hs φ) eq).symm.to_iff.trans (read hs tr cl.1 _ (inside 0))
  let first := fun _ : Fin 1 => (0 : Fin 2)
  have low := (rk_bound_l Z ht hs tr layer.theory).reindex_l first
  have value := prior.single_l Z hw oa lx ht hs cl layer (Φ := Rp_value_d k hs g p)
    (rp_value_l Z hs tr g px)
  exact (fin.reindex_l first).guard_l (low.guard_l value)

end YesMetaZFC.SetTheory.InnerModel
