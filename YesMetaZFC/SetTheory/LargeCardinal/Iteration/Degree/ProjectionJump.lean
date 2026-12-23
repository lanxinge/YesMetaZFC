import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.EventualTables
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.LowerBound
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.UpperBound

/-! # 投射在极限处精确取像的充要条件
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S f P i y a b A n H D β E B G ρ τ : M.Domain}
variable {θ K l : M.Domain}

variable (l : M.Models KP) in
/-- 某个站的投射在本层内，此后作为对象取像，并且它的极限像处
每个参数最终都有了表。 -/
set_predicate Ild_jump_d / ild_jump_m (ω G H P n) in M using l,l.1,(kp_pair_l l) :=
  ⟪∃ i X A f c R θ D ρ y, Ild_row_d(ω,H,P,n,i,X,A,f,c,R,θ,D,ρ) ∧ ρ ∈ θ ∧
    rd_entry0_sat_l(ρ,y,f) ∧ Ild_aligned_d(ω,G,H,P,n,i,ρ) ∧ Ild_filled_d(ω,G,H,P,n,y)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (sys : Ild_limit_d k G H P Y B)
include Z sys

/-- 投射的极限计算只有一种障碍。等价式的右端只检查各站的表与箭头，
不引用极限处的投射，也不要求所有参数共用同一后站。 -/
theoremₛ Ild_limit_d.projection_l (hw : M.IsOmega ω) (sy : Spred_d I e Y B S)
    (ht : Ra_height_d β Y) (wy : M.mem ω Y) (dst : Rth_level_d k ω e Y β n E τ)
    (stable : Ild_stable_d k ω G H P n) (tabs : Ild_tables_d k ω H P n E) :
    Ild_exact_d k ω H P n E τ ↔ ¬ Ild_jump_d k ω G H P n := by
  haveₛ⟨_,ob,ly⟩ := sys.level
  have ot := (ht.nonempty_limit_l Z ob ly wy).1
  constructor
  · rintro exact' ⟨i,X,A,f,c,R,θ,D,ρ,y,row,rt,ry,_,hit⟩
    have full := (sys.full_l Z hw tabs row ry).mpr hit
    have yt := dst.above_full_l Z hw ob ly ht wy ((sys.ordinal_l Z row sy ht ry).mp rt) full
    exact KP.mem_irrefl_d k _ ((exact' _ _ _ _ _ _ _ _ _ row _ _ ry).1.mpr yt)
  intro no
  rcases sys.boundary_l Z sy stable (dst.unfold_l.2.1.ordinal_l ot) with low |
      ⟨i,X,A,f,c,R,θ,D,ρ,y,row,rt,ry,yt,aligned⟩
  · intro i X A f c R θ D ρ row a b ab
    exact ⟨⟨sys.lower_l Z hw sy ht dst stable tabs wy row ab,
      low _ _ _ _ _ _ _ _ _ row _ _ ab⟩,
      fun _ _ _ _ pq tv => (tabs.table_l row ab pq tv).mp⟩
  have hit := (sys.full_l Z hw tabs row ry).mp (dst.unfold_l.2.1.2 _ yt)
  exact (no ⟨i,X,A,f,c,R,θ,D,ρ,y,row,rt,ry,aligned,hit⟩).elim

end YesMetaZFC.SetTheory.LargeCardinal
