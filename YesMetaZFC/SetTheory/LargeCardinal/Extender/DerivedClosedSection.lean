import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedClosedQuotient
import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedLowSection
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHereditaryLevel
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCommonImage

/-! # 同一可数闭壳导出的全部零次长商

从正则遗传层中的一个局部后继开始，实际取壳、逆坍塌和低层限制图。
全部作用段共用同一个测度族、同一个低层目标及同一个被动谓词截面。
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
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

structure Ew_section_d (l : M.Models KP) (ω D d b V β X σ ζ F ρ T B G R Y J j : M.Domain) : Prop where
  source : Ew_source_d l ω d ζ X F
  normal : En_source_d ω d ζ X F
  raw : Ew_raw_d ω d ζ X F G R
  collapse : Wc_map_d G R Y J
  diagonal : Ew_diag_d d ζ J j
  map : Ra_delta_map_d l X Y j
  cofinal : Ra_cofinal_d Y j
  hull : Eg_hull_d ω X j d ζ Y
  trace : Eg_trace_d ω d ζ X j F
  move : Rd_entry_d d ζ j
  same : ∀ x, M.mem x V → ∀ y, Rd_entry_d x y j ↔ Rd_entry_d x y σ
  passive : ∃ A E, Ra_cut_d D X A ∧ Ra_level_d E Y ∧ Spred_s1_emb_d (kp_pair_l l) X A Y E j ∧
    Ra_fin_map_d l X D Y E j ∧ ∀ x, M.mem x T → (M.mem x B ↔ M.mem x E)
  endpoint : (b = β ∧ V = X ∧ T = Y) ∨
    (M.mem b β ∧ Rd_entry_d b ρ j ∧ Rd_entry_d V T j ∧ Ra_card_d ρ Y ∧ Ra_agree_d ζ T Y)

/-- 截面计算只用实际坍塌和生成表示，壳的可数闭性只在取坍塌时使用。 -/
theoremₛ Ew_raw_d.section_l (hw : M.IsOmega ω) (ld : M.IsLimitOrdinal d)
    (lb : M.IsLimitOrdinal b) (lv : InnerModel.Ja_value_d D b V) (ht : Ra_height_d b V)
    (db : M.mem d b) (num : Ra_local_size_d d b V) (cut : Ra_power_cut_d D b V d β X)
    (res : M.IsRestrictionOf I π σ V) (map : Ra_delta_map_d k V U π)
    (pass : Ra_fin_map_d k V D U B π) (high : Rd_entry_d d ζ π)
    (seq : Fseq_space_d I ω ζ S) (fam : Es_family_d I π d ζ S F)
    (sup : Ra_image_union_d π b ρ) (union : Ra_image_union_d π V T)
    (base : Ew_source_d k ω d ζ X F) (norm : En_source_d ω d ζ X F)
    (raw : Ew_raw_d ω d ζ X F G R) (col : Wc_map_d G R Y J) (diag : Ew_diag_d d ζ J j)
    (im : Ra_delta_map_d k X Y j) (co : Ra_cofinal_d Y j)
    (hull : Eg_hull_d ω X j d ζ Y) (trace : Eg_trace_d ω d ζ X j F) :
    Ew_section_d k ω D d b V β X σ ζ F ρ T B G R Y J j := by
  obtain_dep ⟨move,agree,ρ',T',_,sup',_,_,_,un',_,_,_,_,ends⟩ :=
    hull.derived_section_l Z hw ld lb lv ht db num cut map pass high seq fam col.transitive im trace
  obtain rfl := Z.1.eq_of_same_members ρ ρ' fun x => (sup x).trans (sup' x).symm
  obtain rfl := Z.1.eq_of_same_members T T' fun x => (union x).trans (un' x).symm
  have dx := im.inject.1.input_mem_of_pairMember move
  obtain_dep ⟨A,E,ax,_,lev,el,part⟩ := im.passive_l Z hw cut.ordinal cut.level col.transitive co ⟨d,dx⟩
  have common := union.common_l Z (ja_value_closed_l K lb.1 lv) pass part
    (fun x xv y xy => (agree x xv y).mpr xy)
  exact ⟨base,norm,raw,col,diag,im,co,hull,trace,move,
    fun x xv y => (agree x xv y).trans ((res.2 _ _).trans (and_iff_right xv)),
    ⟨A,E,ax,lev,el,part,common⟩,ends⟩

theoremₛ eg_closed_section_l (hw : M.IsOmega ω) (dc : Dc_d I ω)
    (tn : M.TransitiveSet N) (tw : M.TransitiveSet W) (cn : Rd_closed_d N) (wn : M.mem ω N)
    (emb : Spred_s1_emb_d I N D W B σ) (closed : ∀ f, Fn0_d ω N f → M.mem f N)
    (lines : ∀ f, Fn0_d ω ζ f → M.mem f W) (dz : Rd_entry_d d ζ σ)
    (vu : Rd_entry_d V U σ) (ld : M.IsLimitOrdinal d) (lb : M.IsLimitOrdinal b)
    (lv : InnerModel.Ja_value_d D b V) (ht : Ra_height_d b V) (db : M.mem d b)
    (num : Ra_local_size_d d b V) :
    ∃ π S F ρ T, M.IsRestrictionOf I π σ V ∧ Fseq_space_d I ω ζ S ∧ Es_family_d I π d ζ S F ∧
      Ra_delta_map_d k V U π ∧ Ra_fin_map_d k V D U B π ∧ M.IsLimitOrdinal ρ ∧
      Ra_image_union_d π b ρ ∧ Ra_image_union_d π V T ∧ InnerModel.Ja_value_d B ρ T ∧
      Ra_height_d ρ T ∧ Ra_local_size_d ζ ρ T ∧
      ∀ {β X}, Ra_power_cut_d D b V d β X →
        ∃ G R Y J j, Ew_section_d k ω D d b V β X σ ζ F ρ T B G R Y J j := by
  have dv := ((ht d).mp db).1
  have vn := tn _ ((emb.bounded_l k tn tw).inject.1.input_mem_of_pairMember vu)
  have small := ja_enumerable_l Z hw lb lv ht db num
  obtain_dep ⟨π,S,F,res,_,seq,fam,act⟩ := eg_closed_quotient_l Z hw tn tw cn wn emb dz closed
    lines ld.2.1 dc lb.1 lv vn dv small
  obtain ⟨map,pass⟩ := emb.section_l Z tn tw vu res
  have high := (res.2 d ζ).mpr ⟨dv,dz⟩
  obtain_dep ⟨ρ,T,lr,sup,lt,union⟩ := map.initial_limit_l Z pass lb.1 lv lb lv (fun _ h => h)
  have height := sup.height_l Z map pass lb lv ht (fun _ h => h) lr lt union
  have size := sup.local_size_l Z lv ht num map high union lr.1 lt
  refine ⟨π,S,F,ρ,T,res,seq,fam,map,pass,lr,sup,union,lt,height,size,?_⟩
  intro β X cut
  have vx := ja_value_mono_l K cut.above lv cut.level
  obtain_dep ⟨G,R,Y,J,j,base,norm,raw,_,col,diag,im,co,hull,trace,_,_⟩ :=
    act cut.ordinal cut.level vx cut.old
  exact ⟨G,R,Y,J,j,raw.section_l Z hw ld lb lv ht db num cut res map pass high seq fam sup union
    base norm col diag im co hull trace⟩

end YesMetaZFC.SetTheory.LargeCardinal
