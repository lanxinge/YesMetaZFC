import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.Hierarchy

/-! # 从任意有限次数的极限反推站间条件
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j γ f g P i y a b r A V n z t h : M.Domain}
variable {H D q p u v w β m E B L Q T U W G ρ σ τ θ K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (sys : Ild_limit_d k G H P Y B)
include Z sys

theoremₛ Ild_limit_d.common_l (src : Ild_leg_d H P i X A f)
    (dst : Ild_leg_d H P t U C g) (edge : It_map_d G i t j) (ab : Rd_entry_d a b j) :
    ∃ y, Rd_entry_d a y f ∧ Rd_entry_d b y g := by
  haveₛ⟨⟨_,_,_,_,_,_,step⟩,_⟩ := sys.link src dst edge
  haveₛ⟨y,ay⟩ := (src.2.1 a).mp (step.inject.1.input_mem_of_pairMember ab)
  exact ⟨y,ay,sys.commutes_l Z src dst edge ab ay⟩

/-- 所有投影都准确时，沿交换三角形读同一目标条目，便能反推站间判据。
结合最小错误行归纳，得到不提极限理论的充要条件。 -/
theoremₛ Ild_limit_d.criterion_l (hw : M.IsOmega ω) (mw : M.mem m ω)
    (sy : Spred_d I e Y B S) (ht : Ra_height_d β Y) (wy : M.mem ω Y) :
    Ild_tower_d k ω H P m e Y β ↔ Ild_chain_d k ω G H P m := by
  refine ⟨?_,sys.hierarchy_l Z hw mw sy ht wy⟩
  intro tower n nm
  haveₛ⟨_,oy,ly⟩ := sys.level
  have ob := (ht.nonempty_limit_l Z oy ly wy).1
  have nw : M.mem n ω := nm.elim ((hw.isOrdinal k).transitive _ mw _) (fun h => h.symm ▸ mw)
  haveₛ⟨E,τ,dst⟩ := rth_level_exists_l Z hw ob e Y n nw
  haveₛ⟨tabs,exact',ask⟩ := tower n nm E τ dst
  have stable : Ild_stable_d k ω G H P n := by
    intro i X A f c R θ D ρ src t U C g u Q γ V σ j row edge a b ab
    haveₛ⟨y,ay,by'⟩ := sys.common_l Z src.1 row.1 edge ab
    have left := (exact' _ _ _ _ _ _ _ _ _ src _ _ ay).1
    have right := (exact' _ _ _ _ _ _ _ _ _ row _ _ by').1
    refine ⟨left.trans right.symm,?_⟩
    intro p q T W pq tw hit
    haveₛ⟨r,pr,qr⟩ := sys.common_l Z src.1 row.1 edge pq
    haveₛ⟨L,tl,wl⟩ := sys.common_l Z src.1 row.1 edge tw
    exact (tabs.table_l row by' qr wl).mpr ((tabs.table_l src ay pr tl).mp hit)
  refine ⟨stable,(sys.projection_l Z hw sy ht wy dst stable tabs).mp exact',?_⟩
  intro lt i X A f c R θ D ρ src t U C g u Q γ V σ j row edge a b p q z v ab pq zv
  haveₛ⟨y,ay,by'⟩ := sys.common_l Z src.1 row.1 edge ab
  haveₛ⟨r,pr,qr⟩ := sys.common_l Z src.1 row.1 edge pq
  haveₛ⟨w,zw,vw⟩ := sys.common_l Z src.1 row.1 edge zv
  exact (ask lt _ _ _ _ _ _ _ _ _ src _ _ _ _ _ _ ay pr zw).trans
    (ask lt _ _ _ _ _ _ _ _ _ row _ _ _ _ _ _ by' qr vw).symm

end YesMetaZFC.SetTheory.LargeCardinal
