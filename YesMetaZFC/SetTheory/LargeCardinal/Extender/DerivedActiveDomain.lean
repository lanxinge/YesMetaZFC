import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedLowSection
import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedDomain

/-! # 零次长商中活动应答的连续性判据

设原行临界点 d 低于长商输入基数 κ。原图 π 只给在共同的后继层上。
先由相同的测度测试识别低段，再将活动行的测试域界改写为 sup π[b]，
其中 b 是原行临界点的内部后继。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}

variable (hw : M.IsOmega ω) (oy : M.IsOrdinal α) (ly : InnerModel.Ja_value_d A α Y)
    (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
    (cb : M.mem χ β) (card : Ra_card_d β Y) (small : Ra_local_size_d χ β Y)
    (emb : Ra_delta_map_d k X Y j) (fin : Ra_fin_map_d k X A Y A j)
    (crit : Wd_crit_d I X j d d') (span : Eg_hull_d ω X j d β Y)
    (dc : M.mem d χ) (bound : Eg_bound_d ω X j d β χ)
include hw oy ly lx acc cb card small emb fin crit span dc bound
variable (trace : Eg_trace_d ω d β X j F)
include trace

theoremₛ Eg_hull_d.derived_domain_l (gap : ¬ Ra_number_d d X χ)
    (lu : InnerModel.Ja_value_d A θ U) (ou : M.IsOrdinal θ) (hu : Ra_height_d θ U)
    (kt : M.mem κ θ) (dk : M.mem d κ) (nk : ¬ Ra_number_d d U κ)
    (agree : Ra_agree_d κ U X)
    (base : Ra_delta_map_d k U W π) (kz : Rd_entry_d κ ζ π)
    (seq : Fseq_space_d I ω ζ S) (fam : Es_family_d I π κ ζ S G)
    (tz : M.TransitiveSet X') (map : Ra_delta_map_d k X X' j₀)
    (hull : Eg_hull_d ω X j₀ κ ζ X') (derived : Eg_trace_d ω κ ζ X j₀ G) :
    ∃ b H H' d₀ b' ρ A' T, M.mem d b ∧ M.MemberSubset b κ ∧ Ra_card_d b X ∧ Ra_local_size_d d b X ∧
      Eg_active_d ω A X d b χ β F H ∧ Spred_s1_emb_d I X H X' H' j₀ ∧ Ra_closed_d H' X' ∧
      Rd_entry_d d d₀ π ∧ Rd_entry_d b b' π ∧ Ra_image_union_d π b ρ ∧
      M.IsLimitOrdinal ρ ∧ M.MemberSubset ρ b' ∧ InnerModel.Ja_value_d A' ρ T ∧
      Eg_domain_d ω d₀ X' H' T ∧ (Eg_total_d ω d₀ X' H' ↔ ρ = b') := by
  have ob := card.2.1
  have src := ja_generated_source_l Z hw ob lx (agree.sub _ agree.index)
  obtain_dep ⟨r,_,kr⟩ := map.inject.1.2.2 κ (agree.sub _ agree.index)
  have same := hull.agreement_l Z hw ou lu agree src map kr base kz derived (fam.trace_l Z seq U) tz
  obtain_dep ⟨A',_,pass⟩ := map.trace_l Z tz A
  obtain_dep ⟨b,V,H,d₀,b',V',H',ρ,T,db,_,bc,num,_,act,_,dd,bb,_,_,_,_,_,_,cl,_,s1,_,lr,rb,sup,lt,_,dom,total⟩ :=
    span.indexed_domain_l Z hw oy ly lx acc cb card small emb fin crit dc bound trace gap tz map pass
      (hull.member_cofinal_l Z lx map)
  have cu := (ja_value_closed_l K ou lu).1
  have du := ja_value_trans_l K lu κ agree.index d dk
  have ok := ou.mem kt
  have bk : M.MemberSubset b κ := by
    rcases KP.ordinal_trichotomy_l k bc.2.1 ok with eq | lt | gt
    · exact eq ▸ fun _ h => h
    · exact ok.transitive b lt
    obtain_dep ⟨f,fx,inj⟩ := num κ gt
    obtain_dep ⟨P,pu,prod⟩ := ja_prod_l k cu agree.index du
    exact (nk ⟨f,agree.subset_l k cu src.closed pu fx (fun p h => (prod p).mpr (inj.1.1 p h)),inj⟩).elim
  have bt := KP.ordinal_mem_transitive_of_subset_l k bc.2.1 ok bk ou.transitive kt
  have sup' : Ra_image_union_d π b ρ := fun x => (sup x).trans (exists_congr fun i =>
    and_congr_right fun ib => exists_congr fun t => and_congr
      (same i (ja_value_trans_l K lu κ agree.index _ (bk i ib)) t) Iff.rfl)
  exact ⟨b,H,H',d₀,b',ρ,A',T,db,bk,bc,num,act,s1,cl,(same _ du _).mp dd,
    (same _ ((hu b).mp bt).1 _).mp bb,sup',lr,rb,lt,dom,total⟩

end YesMetaZFC.SetTheory.LargeCardinal
