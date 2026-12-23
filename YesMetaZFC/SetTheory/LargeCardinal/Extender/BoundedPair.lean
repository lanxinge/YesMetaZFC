import YesMetaZFC.SetTheory.LargeCardinal.Extender.ReflectionHull
import YesMetaZFC.Model.SetTheory.LevyReflection.Selection
import YesMetaZFC.SetTheory.LargeCardinal.Extender.BoundedReflection
import YesMetaZFC.Model.SetTheory.LevyReflection.Pair
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaCardinal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTransitiveKP

/-! # 第二轮共同后继共尾度非 ω 的两根复制

给壳的每个参数连同两根及公共点集编码。若该编码在上方遗传层中
满足给定公式，则下方也能实现一个仍满足该公式的可数模型对。
初次选壳可以带上额外参数及反射公式。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ m u' v' w' E E' B B' J L Q s T c' r : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {N₀ S' B₂ P₀ P₁ D₂ V₁ W₁ Y₁ U₁ e₂ L₀ D₁ B₀ B₁ T₁ I₀ I₁ σ₀ σ₁ F₀ F₁ j₁ π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

variable (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I χ) (wc : M.mem ω χ)
    (hh : H_d I χ W) (tn : M.TransitiveSet N) (wn : M.mem ω N)
    (emb : Spred_emb_d I ω N H W H' σ)
    (yy : Rd_entry_d Y₀ Y' σ) (pp : Rd_entry_d P P' σ) (step : Rd_entry_d d ζ σ)
    (vv : Rd_entry_d V V' σ) (sub : M.MemberSubset T₀ V')
include hw reg wc hh tn wn emb yy pp step vv sub
variable (ld : M.IsLimitOrdinal d) (lb : M.IsLimitOrdinal b)
    (lv : InnerModel.Ja_value_d A b V) (ht : Ra_height_d b V) (db : M.mem d b)
    (num : Ra_local_size_d d b V) (cut : Ra_power_cut_d A b V d β X)
include ld lb lv ht db num cut
variable (rv : M.mem r V) (gen : Ra_generated_d k ω A X r p)
    (acc : Ra_acceptable_d k A β) (ty : M.TransitiveSet Y) (map : Ra_delta_map_d k X Y j)
    (fin : Ra_fin_map_d k X A Y Q j) (co : Ra_cofinal_d Y j) (dz : Rd_entry_d d ζ j)
    (hull : Eg_hull_d ω X j d ζ Y)
    (ends : (V = X ∧ T₀ = Y) ∨ Rd_entry_d V T₀ j)
include rv gen acc ty map fin co dz hull ends

theoremₛ Eg_hull_d.bounded_pair_l (cf : ¬ M.IsCofinality I ω b)
    (same : ∀ x, M.mem x V → ∀ y, Rd_entry_d x y j → Rd_entry_d x y σ)
    (first : M.TransitiveSet Y') (left : M.MemberSubset P' Y') (right : M.MemberSubset Q Y)
    (level : Ra_level_d Q Y) (old : M.MemberSubset T₀ Y') (cur : M.MemberSubset T₀ Y) (mark : M.mem ζ T₀)
    (small : M.CardinalLessOrEqual I E ω) (Φ : List Lr_formula) :
    ∃ N₀ τ U B₀ U' B₁ T δ j₀ g, Lr_map_d k ω N₀ τ Φ ∧ M.CardinalLessOrEqual I N₀ ω ∧
      (∀ y, M.mem y E → ∃ x, Rd_entry_d x y τ) ∧ Lr_sections_d k ω τ ∧ Lr_choices_d N₀ ∧ Ek_hull_d N₀ ∧
      Lr_pair_d k ω ω Y' P' Y Q T₀ ζ τ U B₀ U' B₁ T δ j₀ g ∧
      ∀ p₀, M.mem p₀ N₀ → ∃ e, Rdg_small_d k ω N₀ e U B₀ U' B₁ T δ p₀ ∧
        ∀ φ : Formula 1 1, φ.FreeClosed → Rh_holds_d W e φ →
          ∃ N₀ e U B₀ U' B₁ T δ p₀ j₀ g, Rdg_small_d k ω N₀ e U B₀ U' B₁ T δ p₀ ∧
            Rh_holds_d W e φ ∧ Spred_emb_d I ω U B₀ Y₀ P j₀ ∧
            Ra_delta_map_d k U' X g ∧ Ra_fin_map_d k U' B₁ X A g ∧ Ra_cards_d U' X g ∧
            Rd_entry_d δ d j₀ ∧ Rd_entry_d δ d g ∧
            ∀ x, M.mem x T → ∃ y, M.mem y V ∧ Rd_entry_d x y j₀ ∧ Rd_entry_d x y g := by
  have inf : M.IsInfiniteCardinal I ω ω :=
    ⟨ZF.omega_cardinal_l I Z hw,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩
  haveₛ⟨height,keepHeight⟩ := ek_hull_l Z hw
  haveₛ⟨choice,reflect⟩ := ZF.lr_choices_l Z hw (ZFC.dc_l I C hw)
  haveₛ⟨N₀,τ,U,B₀,U',B₁,T,δ,j₀,g,m,size,hit,sec,pair⟩ :=
    ZFC.lr_pair_l C hw inf small (choice :: height :: Φ) first left ty right old cur mark
  have choices := reflect m (List.mem_cons_self ..) size
  have bounds := keepHeight m (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have m' : Lr_map_d k ω N₀ τ Φ := m.small_l
    (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have elem := spred_s1_of_emb_l I Z hw pair.right
  have lev : Ra_level_d B₁ U' := by
    haveₛ⟨_,oa,ly⟩ := level
    exact spred_sigma1_condensation_l I Z hw pair.right_trans oa ly elem
  have keep := elem.cards_l Z pair.right_trans ty
  have part : Ra_fin_map_d k U' B₁ Y Q g := by
    haveₛ⟨_,_,_,_,a,b,r⟩ := elem
    exact r.s0_l.fin_map_l k a b pair.right_trans ty
  haveₛ⟨D,B,R,S,f,D',B',R',S',f',tables,cover⟩ :=
    hull.tables_l Z hw ld lb lv ht db num cut rv gen acc ty map fin co dz ends
      (ZFC.dc_l I C hw) cf same pair.right_size (fn0_of_function_l k part.inject.1)
  refine ⟨N₀,τ,U,B₀,U',B₁,T,δ,j₀,g,m',size,hit,sec,choices,bounds,pair,fun p₀ pn => ?_⟩
  have cl := rt_rd_closed_l m.trans m.ne_l (KPi.models_iff_l.mp m.native).1 k
  haveₛ⟨e,en,code⟩ := rdg_code_exists_l k cl (m.src_l pair.first) (m.src_l pair.left_predicate)
    (m.src_l pair.second) (m.src_l pair.right_predicate) (m.src_l pair.segment) (m.src_l pair.point) pn
  have input : Rdg_small_d k ω N₀ e U B₀ U' B₁ T δ p₀ :=
    ⟨m.trans,size,en,code,pair.left_trans,lev,pair.index⟩
  exact ⟨e,input,fun _ hc good => tables.reflect_l C hw reg wc hh tn wn emb yy pp step vv sub
    (ja_value_trans_l K cut.level) input hc good pair.left pair.marked part keep pair.common cover⟩

end YesMetaZFC.SetTheory.LargeCardinal
