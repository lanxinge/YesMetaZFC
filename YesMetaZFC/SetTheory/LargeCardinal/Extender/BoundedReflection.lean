import YesMetaZFC.SetTheory.LargeCardinal.Extender.BoundedTables
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDiagramReflection
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateClubMap

/-! # 用低表反射可数模型对及其附加性质

对壳 N 不作可数闭假设。第一根取完整内部初等图，第二根恢复保持基数的
有限基图。额外公式在同一 Hχ 内解释，反射后允许换为另一个可数编码。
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

theoremₛ Ew_tables_d.reflect_l (tx : M.TransitiveSet X)
    (tables : Ew_tables_d ω V X A T₀ Y Q σ D B R S f D' B' R' S' f')
    (pair : Rdg_small_d k ω N₀ e U B₀ U' B₁ T δ p₀)
    {φ : Formula 1 1} (hc : φ.FreeClosed) (good : Rh_holds_d W e φ)
    (first : Spred_emb_d I ω U B₀ Y' P' j₀) (mark : Rd_entry_d δ ζ j₀)
    (second : Ra_fin_map_d k U' B₁ Y Q g) (card : Ra_cards_d U' Y g)
    (common : ∀ x, M.mem x T → ∃ y, M.mem y T₀ ∧ Rd_entry_d x y j₀ ∧ Rd_entry_d x y g)
    (cover : ∀ u y, Rd_entry_d u y g → ∃ a, Rd_entry_d a y f') :
    ∃ N₀ e U B₀ U' B₁ T δ p₀ j₀ g, Rdg_small_d k ω N₀ e U B₀ U' B₁ T δ p₀ ∧
      Rh_holds_d W e φ ∧ Spred_emb_d I ω U B₀ Y₀ P j₀ ∧
      Ra_delta_map_d k U' X g ∧ Ra_fin_map_d k U' B₁ X A g ∧ Ra_cards_d U' X g ∧
      Rd_entry_d δ d j₀ ∧ Rd_entry_d δ d g ∧
      ∀ x, M.mem x T → ∃ y, M.mem y V ∧ Rd_entry_d x y j₀ ∧ Rd_entry_d x y g := by
  have tw := ZF.h_transitive_l I Z hh
  have map := (spred_s1_of_emb_l I Z hw emb).bounded_l k tn tw
  have small : M.CardinalLessOrEqual I U' ω := by
    obtain_dep ⟨_,inj⟩ := pair.size
    have un := (pair.code.members_l pair.transitive).2.2.1
    obtainₛ v,inc := ⟪U' ↪ N₀⟫ using I via (pair.transitive U' un)
    exact ZF.exists_compositionInjection Z I inc inj
  obtain_dep ⟨E,s,copy,_⟩ := tables.second.copy_l Z hw (ZFC.dc_l I C hw) small second card cover sub common
  obtain_dep ⟨G,gw,check⟩ := pair.witness_l C hw reg wc hh
    (map.inject.1.output_mem_of_pairMember yy) (map.inject.1.output_mem_of_pairMember tables.domain)
    first mark copy
  obtain_dep ⟨N',z,X',A',U₁,B₂,T₁,δ',p',h,E',s',left,ok,up,point,hit⟩ :=
    check.reflect_l Z hw tn tw wn emb yy pp step tables.domain tables.pairs tables.relation tables.values
      vv hc good gw
  obtain_dep ⟨v,_,fin,keep,sync⟩ := hit.evaluate_l Z hw tables.first
  obtain_dep ⟨x,_,dx,dv⟩ := sync δ' left.point
  have eq : x = d := by
    obtain_dep ⟨_,_,_,_,_,_,m⟩ := up
    exact m.1.1.1.2 _ _ _ dx point
  exact ⟨N',z,X',A',U₁,B₂,T₁,δ',p',h,v,left,ok,up,fin.delta_l Z left.second tx
    ⟨δ',fin.inject.1.input_mem_of_pairMember dv⟩,fin,keep,point,eq ▸ dv,sync⟩

end YesMetaZFC.SetTheory.LargeCardinal
