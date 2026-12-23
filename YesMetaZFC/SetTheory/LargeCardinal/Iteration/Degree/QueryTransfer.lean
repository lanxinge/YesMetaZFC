import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.Blocks
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.LineTest

/-! # 将外部整表的单个条目带到极限
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j γ f g P i x y a b A V n z t H : M.Domain}
variable {D q p u v w β E B Q U G ρ σ τ θ K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (sys : Ild_limit_d k G H P Y B)
include Z sys

theoremₛ Ild_limit_d.row_bound_l (row : Ild_row_d k ω H P n i X A f c R θ D ρ) :
    M.MemberSubset ρ X := by
  haveₛ⟨_,oa,lx⟩ := (sys.leg row.1).1
  haveₛ⟨_,px⟩ := row.2.1.1.2.1
  exact row.2.2.2.bound_subset_l row.2.2.1 (row.2.2.1.nonempty_limit_l Z oa lx px).1

/-- 整张理论即使缺失，也能在极限反射其中单个问题。
一次只需将这个问题的一个成功见证带回共同后站。 -/
theoremₛ Ild_limit_d.query_l (hw : M.IsOmega ω) (ob : M.IsOrdinal β)
    (sy : Spred_d I e Y B S) (ht : Ra_height_d β Y)
    (dst : Rth_level_d k ω e Y β n E τ) (exact' : Ild_exact_d k ω H P n E τ)
    (tests : Ild_queries_d k ω G H P n)
    (src : Ild_row_d k ω H P n i X A f c R θ D ρ) :
    Ild_query_d k ω c X D ρ e Y E τ f := by
  haveₛ⟨_,oa,lx⟩ := (sys.leg src.1).1
  haveₛ⟨_,oy,ly⟩ := sys.level
  haveₛ⟨φ,pr,cl,read⟩ := rg_query_formula_l Z hw
  have fn := (sys.elementary_l Z src.1 src.2.1 sy).inject.1
  intro a b p q z v ab pq zv
  let x : Fin 3 → M.Domain := fun i => [z,a,p].get i
  let y : Fin 3 → M.Domain := fun i => [v,b,q].get i
  have val : ∀ i, Rd_entry_d (x i) (y i) f := by rowₛ
  have left := read (D := D) oa lx src.2.1 (ja_value_closed_l K oa lx) (sys.row_bound_l Z src) x
    (fun i => fn.input_mem_of_pairMember (val i))
  have right := read (D := E) oy ly sy (ja_value_closed_l K oy ly) (dst.bound_subset_l ht ob) y
    (fun i => fn.output_mem_of_pairMember (val i))
  refine left.trans ((sys.block_at_l Z hw ob sy dst exact' src pr cl val ?_).trans right.symm)
  intro t U C g u Q γ V σ j row edge w xw hit
  haveₛ⟨_,ou,lu⟩ := (sys.leg row.1).1
  have step := (sys.arrow_l Z src row edge).inject.1
  have later := read (D := V) ou lu row.2.1 (ja_value_closed_l K ou lu) (sys.row_bound_l Z row) w
    (fun i => step.output_mem_of_pairMember (xw i))
  have test := tests _ _ _ _ _ _ _ _ _ src _ _ _ _ _ _ _ _ _ _ row edge
  exact left.mp ((test _ _ _ _ _ _ (xw 1) (xw 2) (xw 0)).mpr (later.mpr hit))

end YesMetaZFC.SetTheory.LargeCardinal
