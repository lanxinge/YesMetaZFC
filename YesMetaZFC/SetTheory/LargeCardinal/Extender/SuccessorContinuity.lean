import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedHull
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLowFunction
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateImageUnion

/-! # 有限支撑表示在较高后继基数处的连续性

若代表的输入空间属于旧层，则源中的代表函数在旧高度以内的值有严格上界。
将有界断言送到目标，连非常值代表的值也落在较小序数的像中。
这一步只用代表函数是源中的实际集合。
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

theoremₛ Eg_hull_d.continuous_l (hw : M.IsOmega ω) (ld : M.IsLimitOrdinal d)
    (lb : M.IsLimitOrdinal b) (lv : InnerModel.Ja_value_d A b V) (ht : Ra_height_d b V)
    (db : M.mem d b) (num : Ra_local_size_d d b V) (cut : Ra_power_cut_d A b V d β X)
    (mb : M.mem μ b) (map : Ra_delta_map_d k X Y j) (ty : M.TransitiveSet Y)
    (hull : Eg_hull_d ω X j μ L Y) (bb : Rd_entry_d b b' j) :
    Ra_image_union_d j b b' := by
  have tx := ja_value_trans_l K cut.level
  have sub := ja_value_mono_l K cut.above lv cut.level
  have low := ja_generated_source_l Z hw lb.1 lv ((ht μ).mp mb).1
  have ob := lb.1
  have ob' : M.IsOrdinal b' := by
    transferₛ from ob via map.delta using [bb,k,KP.ord0_delta_l] reading KP.ord0_sat_l
  intro y
  constructor
  · intro yb
    have yy := ty _ (map.inject.1.output_mem_of_pairMember bb) _ yb
    obtain_dep ⟨n,nw,a,_,f,fx,fun',g,fg,ay⟩ := (hull.read y).mp yy
    obtain_dep ⟨D,dv,pow⟩ := low.space n nw
    have fn := fun'.at_l Z.1 pow
    obtain_dep ⟨r,rb,bd⟩ := cut.output_bound_l Z hw ld lb lv ht db num dv fx (fn0_function_l k fn).1
    obtain_dep ⟨t,_,rt⟩ := map.inject.1.2.2 r (tx _ (map.inject.1.input_mem_of_pairMember bb) _ rb)
    obtain_dep ⟨E,_,de⟩ := map.inject.1.2.2 D (sub _ dv)
    obtain_dep ⟨T,tt,tr,ft⟩ := ja_transitive_enclosure_l Z cut.level fx
    obtain_dep ⟨U,_,tu⟩ := map.inject.1.2.2 T tt
    have old := fn.retarget_l (C := T) fun _ _ h => (rd_entry_transitive_l tr ft h).2
    have new : Fn0_d E U g := by
      transferₛ from old via map.delta using [de,tu,fg,fn0_delta_l] reading fn0_sat_l
    have bound : Ra_output_bound_d E b' g t := by
      transferₛ from bd via map.delta using [de,bb,fg,rt,ra_output_bound_delta_l] reading ra_output_bound_sat_l
    exact ⟨r,rb,t,rt,bound a (new.bound_l ay).1 y yb ay⟩
  · rintro ⟨r,rb,t,rt,yt⟩
    have tb : M.mem t b' := by
      transferₛ from rb via map.delta using [rt,bb] reading Formula.satisfies_mem_iff
    exact ob'.transitive t tb y yt

/-- 代表是源内集合时，只需把它包进一个传递集合，便能界住由它算出的值。 -/
theoremₛ Eg_hull_d.member_cofinal_l (lx : InnerModel.Ja_value_d A β X)
    (map : Ra_delta_map_d k X Y j) (hull : Eg_hull_d ω X j μ L Y) : Ra_cofinal_d Y j := by
  intro y yy
  obtain_dep ⟨_,_,_,_,f,fx,_,g,fg,ay⟩ := (hull.read y).mp yy
  obtain_dep ⟨T,tt,tr,ft⟩ := ja_transitive_enclosure_l Z lx fx
  obtain_dep ⟨U,_,tu⟩ := map.inject.1.2.2 T tt
  have trans : M.TransitiveSet U := by
    transferₛ from tr via map.delta using [tu] reading Formula.satisfies_isTransitive_iff
  have gu : M.mem g U := by
    transferₛ from ft via map.delta using [fg,tu] reading Formula.satisfies_mem_iff
  exact ⟨T,U,tu,(rd_entry_transitive_l trans gu ay).2⟩

theoremₛ Eg_hull_d.successor_continuous_l (hw : M.IsOmega ω)
    (ob : M.IsOrdinal β) (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
    (ld : M.IsLimitOrdinal d) (db : M.mem d b) (card : Ra_card_d b X)
    (small : Ra_local_size_d d b X) (mb : M.mem μ b) (map : Ra_delta_map_d k X Y j)
    (ty : M.TransitiveSet Y) (hull : Eg_hull_d ω X j μ L Y) (bb : Rd_entry_d b b' j) :
    Ra_image_union_d j b b' := by
  obtain_dep ⟨_,lb,V,lv,ht,num,cut⟩ := card.successor_level_l Z hw ld ob lx db small acc
  exact hull.continuous_l Z hw ld lb lv ht db num cut mb map ty bb

end YesMetaZFC.SetTheory.LargeCardinal
