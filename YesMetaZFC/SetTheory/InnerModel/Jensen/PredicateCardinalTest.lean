import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCardinalBound

/-! # 一个初段同时检验所有较小的基数

可接受层中，任一将 γ 压到更小序数的单射都是 γ × i 的子集。
若 γ 低于内部基数 c，这张图已在序数高度为 c 的初段内。
共尾有界图把这个统一的见证界原样送出。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c c' R S T ν : M.Domain}
variable {Y Y' κ ξ θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ γ' τ ρ : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

set_predicate Ra_injection_pool_d / ra_injection_pool_m (c Y T) in M using (Extensional M) :=
  ⟪∀ γ ∈ c, ∀ i ∈ γ, ∀ f ∈ Y, Co_inj0_d(γ,i,f) → f ∈ T⟫

theoremₛ ra_injection_pool_delta_l {l} (c Y T : Term l) : (ra_injection_pool_m c Y T).IsDelta0 :=
  .forallMem _ (.forallMem _ (.forallMem _ (.imp (co_inj0_delta_l ..) (.mem ..))))

theoremₛ Ra_card_d.pool_l (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (ly : Ja_value_d B β Y)
    (acc : Ra_acceptable_d k B β) (card : Ra_card_d c Y) (lr : M.IsLimitOrdinal r)
    (lt : Ja_value_d B r T) (ht : Ra_height_d c T) (ty : M.mem T Y) : Ra_injection_pool_d c Y T := by
  have rb := ra_level_lt_l K ob lr.1 ly lt ty
  intro γ gc i ig f fy inj
  have ic := card.2.1.transitive γ gc _ ig
  obtain_dep ⟨D,dt,prod⟩ := ja_prod_l k (ja_value_closed_l K lr.1 lt).1
    ((ht γ).mp gc).1 ((ht i).mp ic).1
  exact card.subset_l Z hw ob ly rb lr lt ht acc dt fy
    (fun p pf => (prod p).mpr (inj.1.1 p pf))

theoremₛ Ra_injection_pool_d.image_l (ty : M.TransitiveSet Y)
    (map : Ra_delta_map_d k Y V j) (co : Ra_cofinal_d V j)
    (cc : Rd_entry_d c c' j) (tt : Rd_entry_d T T' j)
    (pool : Ra_injection_pool_d c Y T) : Ra_injection_pool_d c' V T' := by
  intro γ gc i ig f fv inj
  obtain_dep ⟨x,y,xy,fy⟩ := co f fv
  have low : Ra_injection_pool_d c x T := fun r rc a ar g gx =>
    pool r rc a ar g (ty x (map.inject.1.input_mem_of_pairMember xy) g gx)
  have high : Ra_injection_pool_d c' y T' := by
    transferₛ from low via map.delta using [cc,xy,tt,ra_injection_pool_delta_l] reading ra_injection_pool_sat_l
  exact high γ gc i ig f fy inj

theoremₛ Ra_injection_pool_d.test_l (tv : M.TransitiveSet V) (pool : Ra_injection_pool_d c V T)
    (tt : M.mem T V) (gc : M.mem γ c) (gv : M.mem γ V) (og : M.IsOrdinal γ) :
    Ra_card_d γ V ↔ Ra_no_drop_d γ T := by
  refine ⟨fun card i ig f ft inj => card.2.2 i ig ⟨f,tv T tt f ft,inj⟩,fun no => ⟨gv,og,?_⟩⟩
  rintro i ig ⟨f,fv,inj⟩
  exact no i ig f (pool γ gc i ig f fv inj) inj

theoremₛ Ra_delta_map_d.reflect_card_l (tx : M.TransitiveSet X)
    (map : Ra_delta_map_d k X Y j) (ab : Rd_entry_d a b j) (card : Ra_card_d b Y) :
    Ra_card_d a X := by
  have ax := map.inject.1.input_mem_of_pairMember ab
  have oa : M.IsOrdinal a := by
    transferₛ from card.2.1 via map.delta using [ab,k,KP.ord0_delta_l] reading KP.ord0_sat_l
  refine ⟨ax,oa,?_⟩
  rintro i ia ⟨f,fx,inj⟩
  obtain_dep ⟨v,_,iv⟩ := map.inject.1.2.2 i (tx _ ax i ia)
  obtain_dep ⟨g,gy,fg⟩ := map.inject.1.2.2 f fx
  have vb : M.mem v b := by
    transferₛ from ia via map.delta using [iv,ab] reading Formula.satisfies_mem_iff
  refine card.2.2 v vb ⟨g,gy,?_⟩
  transferₛ from inj via map.delta using [ab,iv,fg,co_inj0_delta_l] reading co_inj0_sat_l

theoremₛ Ra_card_d.pool_exists_l (hw : M.IsOmega ω) (ob : M.IsOrdinal β)
    (lx : Ja_value_d A β X) (acc : Ra_acceptable_d k A β) (cc : Ra_card_d c X) :
    ∃ T, M.mem T X ∧ Ra_injection_pool_d c X T := by
  by_cases wc : M.mem ω c
  · obtain_dep ⟨r,T,rb,lr,lt,ht⟩ := cc.level_l Z hw ob lx wc
    have tx := ja_value_mem_l K rb lt lx
    exact ⟨T,tx,cc.pool_l Z hw ob lx acc lr lt ht tx⟩
  · have sub : M.MemberSubset c ω := by
      rcases KP.ordinal_trichotomy_l k cc.2.1 (hw.isOrdinal k) with rfl | cw | lt
      · exact fun _ h => h
      · exact (hw.isOrdinal k).transitive c cw
      · exact (wc lt).elim
    exact ⟨c,cc.1,fun i ic j ji f _ h =>
      (ZF.finite_ordinal_not_le_l I Z hw i (sub _ ic) j ji ⟨f,(co_inj0_iff_l k).mp h⟩).elim⟩

end YesMetaZFC.SetTheory.InnerModel
