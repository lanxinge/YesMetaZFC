import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.CopyTable

/-! # 复制区间的起点与逐级检验 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S g P i x a b r A V t D p u : M.Domain}
variable {α β m B J Q T U W G N ρ σ θ O C z n l : M.Domain}

/-- 复制的起点可能在三个位置缺少条件。投射非极限时保留一份具体缺表。
本行或前行没有生成参数时为每个参数给出无名对象。 -/
def Ilc_gap_d (l : M.Models KP) (ω O P i m : M.Domain) : Prop :=
  ∃ U C u Q θ D ρ, ∃ a : Ili_view_d l O P i U C u Q θ,
    Rth_level_d l ω u U θ m D ρ ∧
      ((¬ M.IsLimitOrdinal ρ ∧ M.mem ρ θ ∧
        ∃ p, M.mem p U ∧ ∃ W, Rth_table_d l ω u U θ m ρ p W ∧ ¬ M.mem W U) ∨
      M.IsLimitOrdinal ρ ∧
        ((∃ g, Ru_at_d l ω u U θ m g ∧
          ∀ p, M.mem p U → ∃ x, M.mem x U ∧ ¬ Rp_term_d ω ρ a.2.2.1 g p x) ∨
        Ili_lacks_d l ω θ m a.2.2.1))

/-- 若起点通过，只剩区间内某条实际后继操作的次数不符。 -/
def Ilc_stop_d (l : M.Models KP) (ω T O G R P i t m : M.Domain) : Prop :=
  Ilc_gap_d l ω O P i m ∨ ∃ J, Ili_interval_d T i t J ∧ Ili_mismatch_d l ω T J O G R P m

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
theoremₛ ilc_basis_or_lacks_l (sx : Spred_d I c X A R) :
    Ilc_basis_d k ω θ m sx ∨ Ili_lacks_d k ω θ m sx := by
  apply Classical.or_iff_not_imp_right.mpr
  intro no n D σ su lev low lim
  haveₛ⟨g,tag⟩ := lev.kind_l
  apply Classical.byContradiction
  intro fail
  refine no ⟨n,D,σ,su,lev,low,lim,g,tag,fun p px => ?_⟩
  exact Classical.byContradiction fun missing =>
    fail ⟨p,px,g,tag,fun x xx => Classical.byContradiction fun bad => missing ⟨x,xx,bad⟩⟩
end

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ r e, Rd_entry_d r e O → It_mem_d I e)
    (root : Smem_d I c X Q) (base : Ra_level_d A X) (zero : ∀ x, ¬ M.mem x z)
    (labels : Itp_predicate_d α z O G A P)
include CM tree models root base zero labels

/-- 只输入起点、后面的极限站和内部行号。其余数据全部从树上取得。 -/
theoremₛ Itp_predicate_d.prepare_l (it : Rd_entry_d i t T) (lt : M.mem i t)
    (lim : M.IsLimitOrdinal t) (mw : M.mem m ω) :
    Ilc_stop_d k ω T O G R P i t m ∨
      ∃ J N p Y B e S β, ∃ b : Ili_view_d k O P t Y B e S β,
        Ilc_run_d k ω α T J N O G R P i t m p Y B e S β b := by
  have data := labels.indexed_l CM tree models root base zero
  have ia := (tree.diagram.order.bound _ _ it).1
  haveₛ⟨U,C,u,V,θ,D,ρ,a,lev,check⟩ := data.first_row_l Z tree.omega ia mw
  rcases check with bad | ⟨lim',names⟩
  · exact .inl (.inl ⟨U,C,u,V,θ,D,ρ,a,lev,.inl bad⟩)
  rcases names with miss | ⟨p,px,gen⟩
  · exact .inl (.inl ⟨U,C,u,V,θ,D,ρ,a,lev,.inr ⟨lim',.inl miss⟩⟩)
  rcases ilc_basis_or_lacks_l Z (ω := ω) (θ := θ) (m := m) a.2.2.1 with basis | lack
  case inr => exact .inl (.inl ⟨U,C,u,V,θ,D,ρ,a,lev,.inr ⟨lim',.inr lack⟩⟩)
  haveₛ⟨J,seg,out⟩ := labels.run_l CM tree models root base zero it lt lim a lev lim' px gen basis
  rcases out with bad | ⟨N,Y,B,e,S,β,b,run⟩
  · exact .inl (.inr ⟨J,seg,bad⟩)
  exact .inr ⟨J,N,p,Y,B,e,S,β,b,run⟩

end YesMetaZFC.SetTheory.LargeCardinal
