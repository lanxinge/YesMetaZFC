import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInternalCardinal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalModel

/-! # 内部后继基数的宏指标

若第 a 个宏层的高度为内部后继 θ，而 a < θ，
就在结构内把 κ 满射到 a，并同时读取这些宏层的序数截面。
所得 κ 长的高度表共尾于 θ，这与较早证明的有界性矛盾。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω A a X b Y θ κ V Q h L i x y : M.Domain}
variable {α β γ c D E U W C f g : M.Domain}
variable {B P p q r j u v w z ξ η : M.Domain}
variable {H R G t T : M.Domain}

private set_predicate Ra_ord_row_d / ra_ord_row_m (θ X a F g r j) in M :=
  ⟪∃ i ∈ a, ∃ B ∈ X, rd_entry0_sat_l(j,i,g) ∧ rd_entry0_sat_l(i,B,F) ∧
    ∀ x ∈ θ, x ∈ r ↔ x ∈ B⟫

section
variable (hw : M.IsOmega ω) (lk : M.IsLimitOrdinal κ) (la : M.IsLimitOrdinal a)
    (lx : Ja_value_d A a X) (ht : Ra_height_d θ X) (lim : M.IsLimitOrdinal θ)
    (kt : M.mem κ θ) (small : Ra_local_size_d κ θ X) (cut : Ra_power_cut_d A a X κ c U)
    (xu : M.mem X U)
include Z hw lk la lx ht lim kt small cut xu

theoremₛ Ra_power_cut_d.fixed_height_l : a = θ := by
  have inc := ja_value_mono_l K cut.above lx cut.level
  rcases KP.ordinal_trichotomy_l k la.1 lim.1 with eq | at' | ta
  · exact eq
  · have au := inc a ((ht a).mp at').1
    have ku := inc κ ((ht κ).mp kt).1
    obtain_dep ⟨η,eu,part⟩ := ja_ordinal_part_l Z cut.ordinal cut.level xu
    have tu : M.mem θ U := Z.1.eq_of_same_members η θ (fun x => (part x).trans (ht x).symm) ▸ eu
    obtain_dep ⟨h,hx,inj⟩ := small a at'
    obtain_dep ⟨g,gu,fn,onto,_⟩ := ja_retract_l Z cut.ordinal cut.level ku au la.2.1
      (inc _ hx) ((co_inj0_iff_l k).mp inj)
    obtain_dep ⟨F,fu,hist⟩ := ra_history_local_l Z la.1 lx xu (ja_value_trans_l K cut.level)
      (ja_value_closed_l K cut.ordinal cut.level)
    have read := (ra_history_sound_l Z hist).2
    let φ : Delta0BinarySchema 5 := {
      code := closedₛ ra_ord_row_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest
      delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
        (.conj (rd_entry0_delta_l ..) (.forallMem _ (.iff (.mem ..) (.mem ..)))))) }
    let e : Env M 5 := ⟨fun i => [θ,X,a,F,g].get i,fun _ => X⟩
    have sat r j : φ.toBinarySchema.denote e r j ↔ Ra_ord_row_d θ X a F g r j := readₛ ra_ord_row_sat_l Z.1 ..
    obtain_dep ⟨G,Gu,ranks,row⟩ := ja_uniform_l Z cut.ordinal cut.level ku tu φ e
      (Fin.cases tu (Fin.cases xu (Fin.cases au (Fin.cases fu (Fin.cases gu (fun i => i.elim0)))))) (by
        intro j jk
        obtain_dep ⟨i,ia,ji⟩ := fn.2.2 j jk
        obtain_dep ⟨B,bx,ib⟩ := hist.2.1.2.1 i ia
        obtain_dep ⟨r,rx,pr⟩ := ja_ordinal_part_l Z la.1 lx bx
        have tb := ja_value_trans_l K (read i B ib)
        have ord := KP.ordinal_of_transitive_l k (A := r)
          (fun x xr y yx => (pr y).mpr ⟨tb x ((pr x).mp xr).1 y yx,((pr x).mp xr).2.mem yx⟩)
          (fun x xr => ((pr x).mp xr).2)
        exact ⟨r,(ht r).mpr ⟨rx,ord⟩,(sat r j).mpr ⟨i,ia,B,bx,ji,ib,
          fun x xt => (pr x).trans (and_iff_left (lim.1.mem xt))⟩⟩)
    obtain_dep ⟨d,dt,bd⟩ := cut.bounded_l Z hw lk la.1 lx lim ht kt small Gu (fn0_function_l k ranks).1
    obtain_dep ⟨i,ia,T,lt,dt'⟩ := (ja_limit_l K la lx d).mp ((ht d).mp dt).1
    obtain_dep ⟨j,jk,ji⟩ := onto i ia
    obtain_dep ⟨r,rt,jr⟩ := ranks.2.1 j jk
    obtain_dep ⟨i',_,B,_,ji',ib,pr⟩ := (sat r j).mp (row j r jr)
    obtain rfl := fn.1.2 j i i' ji ji'
    obtain rfl := ja_value_unique_l K lt (read i B ib)
    exact (KP.mem_irrefl_d k d ((lim.1.mem dt).transitive r (bd j r jk rt jr) d ((pr d dt).mpr dt'))).elim
  · exact (KP.mem_irrefl_d k θ ((ht θ).mpr ⟨ja_value_ordinals_l K la.1 lx θ ta,lim.1⟩)).elim

end
variable (hw : M.IsOmega ω) (lk : M.IsLimitOrdinal κ)
    (oc : M.IsOrdinal c) (lu : Ja_value_d A c U) (kt : M.mem κ θ)
    (card : Ra_card_d θ U) (num : Ra_local_size_d κ θ U)
include Z hw lk oc lu kt card num
theoremₛ Ra_card_d.successor_level_l (acc : Ra_acceptable_d k A c) :
    M.mem θ c ∧ M.IsLimitOrdinal θ ∧ ∃ X, Ja_value_d A θ X ∧ Ra_height_d θ X ∧
      Ra_local_size_d κ θ X ∧ Ra_power_cut_d A θ X κ c U := by
  have wt := KP.ordinal_mem_transitive_of_subset_l k (hw.isOrdinal k) lk.1
    (hw.subset_limitOrdinal k lk) card.2.1.transitive kt
  have lim := card.limit_l Z hw oc lu wt
  obtain_dep ⟨a,X,ac,la,lx,ht⟩ := card.level_l Z hw oc lu wt
  have cut := card.agree_l Z oc lu ac lx ht acc kt
  have sx := card.local_size_l Z hw oc lu ac la lx ht acc kt num
  have eq := cut.fixed_height_l Z hw lk la lx ht lim kt sx (ja_value_mem_l K ac lx lu)
  subst a
  exact ⟨ac,lim,X,lx,ht,sx,cut⟩

/-- 内部后继层的模型公理和遗传大小刻画使用同一个实际载体。 -/
theoremₛ Ra_card_d.successor_model_l (acc : Ra_acceptable_d k A c) :
    ∃ X, Ja_value_d A θ X ∧ Ra_height_d θ X ∧ M.mem X U ∧
      (∃ ne, (rt_model_l X ne).Models ZFCMinus) ∧
      ∀ x, M.mem x X ↔ ∃ T, M.mem T U ∧ M.TransitiveSet T ∧ M.mem x T ∧
        ∃ g, M.mem g U ∧ M.IsSetInjectionFromTo I g T κ := by
  obtain_dep ⟨tc,lim,X,lx,ht,small,cut⟩ := card.successor_level_l Z hw lk oc lu kt num acc
  have xu := ja_value_mem_l K tc lx lu
  have ne : Nonempty {x // M.mem x X} := ⟨⟨κ,((ht κ).mp kt).1⟩⟩
  exact ⟨X,lx,ht,xu,⟨ne,cut.model_l Z hw lk lim lx ht kt small xu ne⟩,
    fun _ => cut.hereditary_l Z hw lk lim lx ht kt small⟩

end YesMetaZFC.SetTheory.InnerModel
