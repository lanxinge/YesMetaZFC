import YesMetaZFC.Model.SetTheory.Source.RankSizeInitial
import YesMetaZFC.Model.SetTheory.ProjectCorrespondence
import YesMetaZFC.SetTheory.CumulativeRelativeRead

/-! # 秩初段像上的累积历史 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

/-- 成员满单射的值域若为实际秩层，其内部的层值就是背景中的同一个层值。 -/
theorem image_v_of_rank_range_l (kp : M.Models KP) (kn : N.Models KP)
    (j : M.Domain → N.Domain) (inj : Function.Injective j)
    (full : ∀ a x, N.mem x (j a) ↔ ∃ b, M.mem b a ∧ j b = x)
    {θ U : N.Domain} (rank : V_d (kp_pair_l kn) θ U)
    (range : ∀ x, N.mem x U ↔ ∃ a, j a = x) {α X : M.Domain} (low : V_d (kp_pair_l kp) α X) :
    V_d (kp_pair_l kn) (j α) (j X) := by
  have inside a := (range (j a)).mpr ⟨a,rfl⟩
  let nn : Nonempty {x // N.mem x U} := ⟨⟨j α,inside α⟩⟩
  let L := rt_model_l U nn
  let μ (a : M.Domain) : L.Domain := ⟨j a,inside a⟩
  let H (a : M.Domain) (b : L.Domain) : Prop := j a = b.val
  have left a : ∃ b, H a b := ⟨μ a,rfl⟩
  have right (b : L.Domain) : ∃ a, H a b := (range b.val).mp b.property
  have mem {a b x y} (ax : H a x) (by' : H b y) : M.mem a b ↔ L.mem x y := by
    change M.mem a b ↔ N.mem x.val y.val
    rw [← ax,← by']
    exact ⟨fun h => (full b _).mpr ⟨a,h,rfl⟩,fun h => ((full b _).mp h).elim fun c hc => inj hc.2 ▸ hc.1⟩
  let φ : Formula 1 2 := v_sigma_m (.bound 1) .newest
  let ρ : Env M 2 := ⟨Fin.cases X (fun _ => α),fun _ => α⟩
  let η : Env L 2 := image_env_l μ ρ
  have sat := (pc_formula_l H left right mem φ (v_sigma_m_freeClosed (.bound 1) .newest rfl rfl) ρ η (fun _ => rfl)).mp
    ((v_sigma_sat_l kp ρ (.bound 1) .newest).mpr low)
  have trans := v_transitive_l (kp_pair_l kn) rank
  exact ((vr_sat_l kn trans nn η (.bound 1) .newest).mp sat).absolute_l kn trans (inside X)
    (fun _ _ => v_subset_mem_l (kp_pair_l kn) rank)

end YesMetaZFC.SetTheory.Internal
