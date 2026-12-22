import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTheoryWitness
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMissingProjection

/-! # 首次缺失的正次数理论在旧高度给出短 club

载体就是旧层时，每个严格低级的投射都达到高度。上一行的真理论记录
和第一行的逐项真值都能截取，故直接以缺失表的出现阶段取 club。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable {e : M.Domain}
variable (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal θ) (lx : Ja_value_d A θ X)
    (ht : Ra_height_d θ X) (kt : M.mem κ θ) (num : Ra_local_size_d κ θ X)
include hw lim lx ht kt num

/-- 条目由包含投射界的较早层统一编号。 -/
theoremₛ Rth_table_d.club_l (at' : M.mem a θ)
    (tab : Rth_table_d k ω c X θ n a p t) (out : ¬ M.mem t X)
    (cl : Ra_closed_d W X)
    (read : ∀ z, M.mem z X → (M.mem z t ↔ ∃ v, M.mem v X ∧ Rd_entry_d z v W)) :
    ∃ C, Ra_approach_d k κ θ X C := by
  obtain_dep ⟨α,at'',Y,ly,ay⟩ := (ja_limit_l K lim lx _).mp ((ht a).mp at').1
  obtain_dep ⟨U,f,ux,tr,yu,fx,fn⟩ := ja_container_l Z hw lim lx ht kt num (ja_value_mem_l K at'' ly lx)
  have low := tab.bounded_l Z hw (ja_value_closed_l K (lim.1.mem at'') ly).1
    (ja_nat_subset_l Z hw ly ay) (ja_value_trans_l K ly a ay)
  have sub z (zt : M.mem z t) := tr Y yu z (low z zt)
  refine ja_missing_projection_l Z lim lx ht kt ux fx cl fn (W := t) ?_ out
  intro z
  exact ⟨fun zt => ⟨sub z zt,(read z (ja_value_trans_l K lx _ ux _ (sub z zt))).mp zt⟩,
    fun h => (read z (ja_value_trans_l K lx _ ux _ h.1)).mpr h.2⟩

variable (hs : Spred_d I c X B R) (drop : Rth_drop_d k ω c X θ κ n D ρ)
include hs drop

theoremₛ Rth_drop_d.positive_club_l (mn : M.mem m n) :
    ∃ C, Ra_approach_d k κ θ X C := by
  have idX : M.MemberSubset X X := fun _ h => h
  have idθ : M.MemberSubset θ θ := fun _ h => h
  have sub : M.MemberSubset θ X := fun _ h => ((ht _).mp h).1
  have amen := drop.amenable_l Z hw lim lx ht kt num idX (fun _ h _ => h)
    lim.1 lx hs mn lim.1
  obtain_dep ⟨rt,p,px,t,tab,out⟩ := drop.missing_l Z hw lim.1 kt
  obtain_dep ⟨e,zero,ew⟩ := hw.1.1
  have en := ((hw.isOrdinal k).mem drop.1.unfold_l.1).empty_mem_of_nonempty k ⟨m,mn⟩ zero
  obtain_dep ⟨E,τ,first⟩ := rth_level_exists_l Z hw lim.1 c X e ew
  obtain_dep ⟨H,base⟩ := rth_plot_l Z ω c X θ e
  have ch := base.closed_l Z hw hs amen first kt (first.unfold_l.2.1.2 κ (drop.2.2 _ en _ _ first))
    lim lx ht num
  have source := tab
  rcases source with ⟨empty,_⟩ | ⟨i,im,G,σ,_,prev,next⟩
  · exact (empty m mn).elim
  have high := drop.previous_l Z hw lim.1 sub lim.1 lx hs lim lx ht idX idθ num im prev
  have eq : σ = θ := Z.1.eq_of_same_members σ θ fun x => ⟨prev.unfold_l.2.1.sub_l lim.1 x,high x⟩
  subst σ
  obtain_dep ⟨P,plot⟩ := rth_plot_l Z ω c X θ i
  have cp := plot.closed_l Z hw hs amen prev kt (prev.unfold_l.2.1.2 κ kt) lim lx ht num
  have cd := prev.closed_l Z hw lim lx ht plot cp
  obtain_dep ⟨W,cw,read⟩ := next.witness_l Z lim lx (sub ρ rt) px cd ch hw ht base zero prev
  exact tab.club_l Z hw lim lx ht kt num rt out cw read

end YesMetaZFC.SetTheory.InnerModel
