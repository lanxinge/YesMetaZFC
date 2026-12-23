import YesMetaZFC.SetTheory.LargeCardinal.Extender.ReflectionHull
import YesMetaZFC.Model.SetTheory.LevyReflection.Selection
import YesMetaZFC.Model.SetTheory.LevyReflection.Pair
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CountablePair
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SectionRoots
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaCardinal

/-! # 共用一次可数化的两根复制

先取得两根上的谓词迹，再将整个共同低层连同反例参数放进同一个壳。
第一根和商的逆坍塌都保持完整初等性。第二根的弱凝聚给出真正的
谓词 Jensen 层，故可按有限基本运算、谓词截面和基数作同步求值。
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
variable {α β η χ μ m u' v' w' E E' B B' J L Q T c' r : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {L₀ D₁ B₀ B₁ T₁ I₀ I₁ σ₀ σ₁ F₀ F₁ j₁ π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

variable (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I χ) (wc : M.mem ω χ)
    (hh : H_d I χ W) (tn : M.TransitiveSet N) (cn : Ra_closed_d H N) (wn : M.mem ω N)
    (closed : ∀ f, Fn0_d ω N f → M.mem f N) (emb : Spred_s1_emb_d I N H W H' σ)
    (vv : Rd_entry_d V V' σ) (res : M.IsRestrictionOf I π σ V)
    (ob : M.IsOrdinal b) (lv : InnerModel.Ja_value_d H b V) (agree : Ra_agree_d d V X)
    (oa : M.IsOrdinal β) (lx : InnerModel.Ja_value_d H β X) (acc : Ra_acceptable_d k H β)
    (seq : Fseq_space_d I ω ζ S) (fam : Es_family_d I π d ζ S F)
    (low : Ra_image_union_d π V T₀) (s : Ew_section_d k ω H d b V β X σ ζ F ρ T₀ H' G R Y J j)
include hw reg wc hh tn cn wn closed emb vv res ob lv agree oa lx acc seq fam low s

theoremₛ Ew_section_d.countable_l (yy : Rd_entry_d Y₀ Y' σ) (ty : M.TransitiveSet Y₀)
    (vy : M.MemberSubset V Y₀) (small : M.CardinalLessOrEqual I A' ω) (Φ : List Lr_formula) :
    ∃ D₀ D' Q N' τ U D U' B T δ j₀ g f h,
      Ra_cut_d H Y₀ D₀ ∧ Ra_cut_d H' Y' D' ∧ Rd_entry_d D₀ D' σ ∧
      Ra_level_d Q Y ∧ Ra_fin_map_d k X H Y Q j ∧
      (∀ x, M.mem x T₀ → (M.mem x H' ↔ M.mem x Q)) ∧
      Lr_map_d k ω N' τ Φ ∧ M.CardinalLessOrEqual I N' ω ∧
      (∀ y, M.mem y A' → ∃ x, Rd_entry_d x y τ) ∧ Lr_sections_d k ω τ ∧ Lr_choices_d N' ∧ Ek_hull_d N' ∧
      Lr_pair_d k ω ω Y' D' Y Q T₀ ζ τ U D U' B T δ j₀ g ∧ Ra_level_d B U' ∧
      Spred_emb_d I ω U D Y₀ D₀ f ∧ Ra_delta_map_d k U' X h ∧
      Ra_fin_map_d k U' B X H h ∧ Ra_cards_d U' X h ∧ Rd_entry_d δ d f ∧ Rd_entry_d δ d h ∧
      ∀ x, M.mem x T → ∀ y, Rd_entry_d x y f ↔ Rd_entry_d x y h := by
  have tw := ZF.h_transitive_l I Z hh
  haveₛ⟨D₀,D',Q,cut,cut',dd,lev,fin,same,qy,ty',_,left,right,ze⟩ :=
    s.roots_l Z tn tw cn emb vv res lv agree.index low yy ty vy
  have map := (emb.section_l Z tn tw vv res).1
  have dz := (res.2 d ζ).mpr ⟨agree.index,(s.same d agree.index ζ).mp s.move⟩
  have inf : M.IsInfiniteCardinal I ω ω :=
    ⟨ZF.omega_cardinal_l I Z hw,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩
  haveₛ⟨height,keepHeight⟩ := ek_hull_l Z hw
  haveₛ⟨choice,reflect⟩ := ZF.lr_choices_l Z hw (ZFC.dc_l I C hw)
  haveₛ⟨N',τ,U,D,U',B,T,δ,j₀,g,m,size,hit,sec,pair⟩ := ZFC.lr_pair_l C hw inf small (choice :: height :: Φ)
    ty' (fun _ h => (cut'.1 _ h).1) s.collapse.transitive qy left right ze
  have choices := reflect m (List.mem_cons_self ..) size
  have bounds := keepHeight m (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have m' : Lr_map_d k ω N' τ Φ := m.small_l
    (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have e := spred_s1_of_emb_l I Z hw pair.right
  have high : Ra_fin_map_d k U' B Y Q g := by
    haveₛ⟨_,_,_,_,a,b,r⟩ := e
    exact r.s0_l.fin_map_l k a b pair.right_trans s.collapse.transitive
  have card := e.cards_l Z pair.right_trans s.collapse.transitive
  have src : Ra_level_d B U' := by
    haveₛ⟨_,oy,ly⟩ := lev
    exact spred_sigma1_condensation_l I Z hw pair.right_trans oy ly e
  haveₛ⟨f,h,copy⟩ := s.raw.pair_l C hw reg wc hh tn cn.1 wn closed emb vv res map dz ob lv agree
    oa lx acc seq fam low s.source s.collapse s.diagonal fin s.cofinal s.move pair.left_trans pair.left_size
    yy dd pair.left pair.right_size src high card pair.index pair.marked pair.common
  exact ⟨D₀,D',Q,N',τ,U,D,U',B,T,δ,j₀,g,f,h,cut,cut',dd,lev,fin,same,m',size,hit,sec,choices,bounds,pair,src,copy⟩

end YesMetaZFC.SetTheory.LargeCardinal
