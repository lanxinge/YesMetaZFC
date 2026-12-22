import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDiagramQuotient
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateApproachableClosure

/-! # 正次数时由旧域上的单值名字直接取短 club

首个缺失级为正，故每个参数的第零行 κ 理论都在大层中。
有一组名字覆盖载体时，先把缺失子集搬到原子图上，再用旧层的分离结论。
否则对每一个参数给出高层中无法用旧名字指定的元素。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal ν) (lu : Ja_value_d A ν U) (ht : Ra_height_d ν U)
    (kn : M.mem κ ν) (num : Ra_local_size_d κ ν U)
    (ux : M.MemberSubset U X) (old : ∀ W, M.mem W X → M.MemberSubset W κ → M.mem W U)
    (tr : M.TransitiveSet X) (cl : Rd_closed_d X) (hs : Spred_d I c X B R)
include hw lim lu ht kn num ux old tr cl hs

theoremₛ Rth_base_d.names_club_l (base : Rth_base_d k ω c X θ D) (full : Rth_full_d X D κ)
    (du : M.mem d U) (defW : Ra_def_subset_d I ω c X d W) (miss : ¬ M.mem W U)
    (px : M.mem p X) (gen : ∀ y, M.mem y X → ∃ w, M.mem w U ∧ Rnm_name_d k X B p w y) :
    ∃ C, Ra_approach_d k κ ν U C := by
  obtain_dep ⟨E,diag,amen⟩ := base.diagram_l Z hw hs lim lu ht kn num ux old tr cl full px
  have tu := ja_value_trans_l K lu
  obtain_dep ⟨e,S,dst⟩ := spred_exists_l I Z ⟨d,du⟩ (fun w h => ((diag w).mp h).1)
  have low := diag.subset_l Z tu dst amen.1 ux hs gen hw tr (tu d du) defW
  exact low.separate_or_club_l Z hw lim lu ht kn num dst amen du miss

/-- 将不能命名的元素定位在旧载体之外。该结论本身不需要大层的谓词可截取。 -/
theoremₛ Rth_drop_d.names_l (ot : M.IsOrdinal θ) (drop : Rth_drop_d k ω c X θ κ n D ρ)
    (mn : M.mem m n) (du : M.mem d U) (defW : Ra_def_subset_d I ω c X d W) (miss : ¬ M.mem W U) :
    (∃ C, Ra_approach_d k κ ν U C) ∨ ∀ p, M.mem p X → ∃ y, M.mem y X ∧ ¬ M.mem y U ∧
      ∀ w, M.mem w U → ¬ Rnm_name_d k X B p w y := by
  by_cases yes : ∃ C, Ra_approach_d k κ ν U C
  · exact .inl yes
  obtain_dep ⟨e,zero,ew⟩ := hw.1.1
  obtain_dep ⟨G,σ,g⟩ := rth_level_exists_l Z hw ot c X e ew
  have en := ((hw.isOrdinal k).mem drop.1.unfold_l.1).empty_mem_of_nonempty k ⟨m,mn⟩ zero
  have full := g.unfold_l.2.1.2 κ (drop.2.2 e en G σ g)
  refine .inr fun p px => Classical.byContradiction fun no => yes ?_
  apply (g.zero_l zero).names_club_l Z hw lim lu ht kn num ux old tr cl hs full du defW miss px
  intro y yx
  by_cases yu : M.mem y U
  · obtain_dep ⟨w,wu,t,tu,num,tag⟩ := (ja_value_closed_l K lim.1 lu).1.tag_l k 0 yu
    exact ⟨w,wu,Ra_tag_d.literal_l k ⟨t,ux t tu,num,tag⟩⟩
  exact Classical.byContradiction fun h => no ⟨y,yx,yu,fun w wu code => h ⟨w,wu,code⟩⟩

omit tr cl in
/-- 单值 Σ₁ 生成只需 ν 以下实参。此处无需 κ 以下实参已能直接枚举整个载体。 -/
theoremₛ Ra_r1_gen_d.club_l (oa : M.IsOrdinal α) (lx : Ja_value_d V α X) (amen : Ra_closed_d B X)
    (base : Rth_base_d k ω c X θ D) (full : Rth_full_d X D κ)
    (du : M.mem d U) (defW : Ra_def_subset_d I ω c X d W) (miss : ¬ M.mem W U)
    (px : M.mem p X) (gen : Ra_r1_gen_d k ω c X ν p) : ∃ C, Ra_approach_d k κ ν U C :=
  base.names_club_l Z hw lim lu ht kn num ux old (ja_value_trans_l K lx) amen.1 hs full du defW miss px
    (fun _ yx => gen.names_l Z hw oa lx hs amen (ja_value_closed_l K lim.1 lu).1
      (ja_nat_subset_l Z hw lu du) (fun x h => ((ht x).mp h).1) ux px yx)

end YesMetaZFC.SetTheory.InnerModel
