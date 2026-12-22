import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaTrace

/-! # 把真低级理论降回旧层

首个缺失级为正时，用第零行的 κ 理论测试「该编号的原像带有标记」。
在旧层中取原像就得到解释谓词的截面。整张低阶理论的条目也可用同样的
旧层编号处理，而不要求新载体上的解释谓词事先可截取。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable {E f : M.Domain}

variable (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal ν) (lu : Ja_value_d A ν U)
    (ht : Ra_height_d ν U) (kn : M.mem κ ν) (num : Ra_local_size_d κ ν U)
    (ux : M.MemberSubset U X) (old : ∀ W, M.mem W X → M.MemberSubset W κ → M.mem W U)
include hw lim lu ht kn num ux old

/-- 序数界低于 ν 的完整理论一旦属于大层，就属于旧层。 -/
theoremₛ Rth_table_d.low_l (oa : M.IsOrdinal α) (lx : Ja_value_d V α X)
    (an : M.mem a ν) (tab : Rth_table_d k ω c X θ n a p t) (tX : M.mem t X) : M.mem t U := by
  obtain_dep ⟨β,bn,Y,ly,ay⟩ := (ja_limit_l K lim lu a).mp ((ht a).mp an).1
  obtain_dep ⟨C,f,_,tc,yc,fu,fn⟩ := ja_container_l Z hw lim lu ht kn num (ja_value_mem_l K bn ly lu)
  have sub := tab.bounded_l Z hw (ja_value_closed_l K (lim.1.mem bn) ly).1
    (ja_nat_subset_l Z hw ly ay) (ja_value_trans_l K ly a ay)
  have tx : M.MemberSubset t C := fun z zt => tc Y yc z (sub z zt)
  obtain_dep ⟨E,ex,ek,read⟩ := ja_compress_subset_l Z oa lx (ux _ ((ht κ).mp kn).1) (ux _ fu) fn tX tx
  exact ja_preimage_mem_l Z lim.1 lu fu (old E ex ek) read

variable (oa : M.IsOrdinal α) (lx : Ja_value_d V α X)
    (hs : Spred_d I c X B R) (drop : Rth_drop_d k ω c X θ κ n D ρ) (mn : M.mem m n)
include oa lx hs drop mn

/-- 有严格低级时，从第零行在 κ 上的完整性恢复旧层中的谓词截面。 -/
theoremₛ Rth_drop_d.amenable_l (ot : M.IsOrdinal θ) : Ra_closed_d B U := by
  obtain_dep ⟨e,empty,ew⟩ := hw.1.1
  obtain_dep ⟨G,σ,g⟩ := rth_level_exists_l Z hw ot c X e ew
  have en := ((hw.isOrdinal k).mem drop.1.unfold_l.1).empty_mem_of_nonempty k ⟨m,mn⟩ empty
  have full := g.unfold_l.2.1.2 κ (drop.2.2 e en G σ g)
  let φ : Formula 1 2 := .mem .newest .newest
  apply (g.zero_l empty).trace_l Z hw hs (Φ := fun x _ => M.mem x B) (φ := φ)
    (.bounded (.predicate _)) ⟨rfl,rfl⟩ _ lim lu ht kn num ux old (ja_value_trans_l K lx)
    (ja_value_closed_l K oa lx).1 full (ux κ ((ht κ).mp kn).1) (fun _ _ => Iff.rfl)
  intro η
  exact (Formula.satisfies_mem_iff ..).trans (spred_read_l I k hs (η.bound 0).val (η.bound 0).val).1

omit hs drop mn in
/-- 任意参数都允许留在大层。只有理论的序数界需要小于旧高度。 -/
theoremₛ Rth_level_d.low_table_l (ot : M.IsOrdinal θ) (h : Rth_level_d k ω c X θ n D ρ)
    (an : M.mem a ν) (ar : M.mem a ρ) (px : M.mem p X) :
    ∃ t, M.mem t U ∧ Rth_table_d k ω c X θ n a p t := by
  obtain_dep ⟨t,tx,row⟩ := h.unfold_l.2.1.2 a ar p px
  have tab := ((h.entry_l Z hw ot).mp row).2.2.2
  exact ⟨t,tab.low_l Z hw lim lu ht kn num ux old oa lx an tx,tab⟩

end YesMetaZFC.SetTheory.InnerModel
