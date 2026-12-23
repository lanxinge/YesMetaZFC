import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.AdjacentTable
import YesMetaZFC.SetTheory.LargeCardinal.Extender.TableDomain
import YesMetaZFC.SetTheory.LargeCardinal.Extender.TableLookup
import YesMetaZFC.SetTheory.LargeCardinal.Extender.FragmentNumber
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.AcceptableTree
import YesMetaZFC.SetTheory.LargeCardinal.Extender.TableInternalComposition
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaReflection

/-! # 在下一作用段内取得实际交错边的全部测试表
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d γ P i b r A V n h H D F α β μ : M.Domain}
variable {E B J L Q s T U W G N V' V₀ d₀ J' G' O K K₁ K₂ S₁ S₂ : M.Domain}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ Itv_adjacent_d.critical_l (adj : Itv_adjacent_d k ω O A d μ V U h) :
    M.mem ω d ∧ Ra_card_d d V ∧ ∃ K S, Ep_source_d I ω d K V S := by
  haveₛ⟨_,_,_,K,S,_,_,_,_,_,_,edge,_,src,_⟩ := adj
  haveₛ⟨b,crit,_⟩ := edge.critical
  refine ⟨?_,crit.card_l Z edge.map (fun _ h => h) crit.source,K,S,src⟩
  rcases KP.ordinal_trichotomy_l k (src.omega.isOrdinal k) crit.ordinal with eq | lt | gt
  · subst d
    have ww := edge.map.omega_l k Z src.omega src.omega_mem
    exact (crit.moved (edge.map.inject.1.1.2 _ _ _ ww crit.image)).elim
  · exact lt
  exact (KP.mem_irrefl_d k _ (src.below _ gt)).elim

end

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d P β X) (acc : Ra_acceptable_d k P β)
include root lim lx acc

/-- 由供体取真实低片段，在供体内重建整张表。下一站将 μ 看成基数，
故供体无法压小 μ，表在供体内的输入域有共同的 μ 长枚举。 -/
theoremₛ Itv_adjacent_d.table_l (adj : Itv_adjacent_d k ω O A d μ V U h) :
    ∃ E, M.mem E U ∧ Ek_reflect_d ω A d μ V U E := by
  haveₛ⟨W,L,F,K,S,K₁,S₁,K₂,S₂,dm,ml,edge,agree,src,next,dst,both,⟨_,emb⟩,owner⟩ := adj
  haveₛ⟨r,b,N,T,J,J',rb,mn,small,large,original,target,cu,fn⟩ := owner
  haveₛ⟨D,γ,_,og,ln,an⟩ := tree.acceptable_l CM models root lim lx acc rb mn
  haveₛ⟨E,refl',image⟩ := agree.table_l Z dm ml edge src next dst both emb
  have table := refl'.2.2.1
  have subst := refl'.2.2.2.2.2.1
  have sub := target.subset_l
  have card := sub.card_l Z large dst cu
  have wm := KP.ordinal_mem_transitive_of_subset_l k (tree.omega.isOrdinal k)
    (cu.2.1.mem dm) src.below cu.2.1.transitive dm
  have reverse : Ea_agree_d ω d V N := fun n H Y nw sp low => (original _ _ _ nw sp low).symm
  haveₛ⟨B,tests⟩ := ek_tests_l k ω d V
  have pool := tests.agree_l Z src small (cu.2.1.mem dm) reverse
  have bn := (pool.cover_l Z tree.omega og ln an wm card dm).1
  haveₛ⟨G',gn,piece⟩ := eg_owned_piece_l Z tree.omega large.transitive mn large.theory
    large.omega_mem large.cardinal_mem fn bn
  have space := large.finite_l k
  have en := (image _ space).inside_l Z src space edge.map edge.trace
    (edge.length.transitive _ ml) tests piece table subst large small.cardinal_mem bn gn
  exact ⟨E,table.transport_l Z tree.omega og ln an wm card dm large dst sub en,refl'⟩

theoremₛ Itv_station_d.level_l (sv : Itv_station_d ω T O G R d V) :
    ∃ D γ, M.IsOrdinal γ ∧ InnerModel.Ja_value_d D γ V ∧ Ra_acceptable_d k D γ := by
  haveₛ⟨i,b,S,_,ib,key⟩ := sv
  haveₛ⟨V',S',mv,_⟩ := models _ _ ib
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M key mv.1.1
  haveₛ⟨D,γ,_,og,lv,av⟩ := tree.acceptable_l CM models root lim lx acc ib mv
  exact ⟨D,γ,og,lv,av⟩

/-- 旧表在当前作用段内，其行号由较小临界点上的测试组成。
先将旧表送进下一作用段，再在该段中合成两张实际的表。 -/
theoremₛ Itv_adjacent_d.extend_l (adj : Itv_adjacent_d k ω O A d μ V U h)
    (sv : Itv_station_d ω T O G R d V) (ev : M.mem E V)
    (old : Ek_reflect_d ω A d₀ d V₀ V E) : ∃ H, M.mem H U ∧ Ek_reflect_d ω A d₀ μ V₀ U H := by
  haveₛ⟨F,fu,new⟩ := adj.table_l CM tree models root lim lx acc
  haveₛ⟨wd,card,_,_,src⟩ := adj.critical_l Z
  haveₛ⟨D,γ,og,lv,av⟩ := sv.level_l CM tree models root lim lx acc
  haveₛ⟨_,_,_,_,_,_,_,_,_,dm,_,_,_,_,_,dst,_,_,owner⟩ := adj
  haveₛ⟨_,_,_,_,_,_,_,_,_,_,one,two,_⟩ := owner
  have low := two.subset_l.mono_l Z (new.2.1.transitive _ dm)
  have sub : Ea_subset_d ω d V U := fun n B Y nw s yb yv =>
    low n B Y nw s yb ((one n B Y nw s yb).mpr yv)
  haveₛ⟨_,upper⟩ := sub.alphabet_l Z src dst card.2.1
  have eu := old.2.2.1.transport_l Z tree.omega og lv av wd card old.1 src upper sub ev
  exact old.internal_comp_l Z dst new eu fu

end YesMetaZFC.SetTheory.LargeCardinal
