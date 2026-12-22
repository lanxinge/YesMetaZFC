import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedLowGraph
import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedNormal

/-! # 长商与原图的共同后继截面

原图 π 只在 V=J_b 上给定。由 π 导出的测度族作用于 X。
若 X 的低层是 V 且 d 子集未变，实际有限支撑图 j 在整个 V 上等于 π。
记 ρ=sup π[b]。若 V∈X，则 j(b)=ρ，若 X=V，则 ρ 就是商的高度。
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

variable (hw : M.IsOmega ω) (ld : M.IsLimitOrdinal d) (lb : M.IsLimitOrdinal b)
    (lv : InnerModel.Ja_value_d A b V) (ht : Ra_height_d b V)
    (db : M.mem d b) (num : Ra_local_size_d d b V) (cut : Ra_power_cut_d A b V d β X)
    (map : Ra_delta_map_d k V W π) (pass : Ra_fin_map_d k V A W B π)
    (dz : Rd_entry_d d ζ π) (seq : Fseq_space_d I ω ζ S) (fam : Es_family_d I π d ζ S F)
    (ty : M.TransitiveSet Y) (emb : Ra_delta_map_d k X Y j)
    (hull : Eg_hull_d ω X j d ζ Y) (trace : Eg_trace_d ω d ζ X j F)
include hw ld lb lv ht db num cut map pass dz seq fam ty emb hull trace

theoremₛ Eg_hull_d.derived_section_l :
    Rd_entry_d d ζ j ∧ (∀ x, M.mem x V → ∀ y, Rd_entry_d x y j ↔ Rd_entry_d x y π) ∧
    ∃ ρ U, M.IsLimitOrdinal ρ ∧ Ra_image_union_d π b ρ ∧ Ra_image_union_d j b ρ ∧
      InnerModel.Ja_value_d B ρ U ∧ Ra_height_d ρ U ∧ Ra_image_union_d π V U ∧
      Ra_image_union_d j V U ∧ M.MemberSubset U Y ∧ M.mem ζ ρ ∧ Ra_local_size_d ζ ρ U ∧
      ((b = β ∧ V = X ∧ U = Y) ∨
        (M.mem b β ∧ Rd_entry_d b ρ j ∧ Rd_entry_d V U j ∧ Ra_card_d ρ Y ∧ Ra_agree_d ζ U Y)) := by
  have agree := cut.agree_l Z hw lb lv ht db num
  have src := ja_generated_source_l Z hw cut.ordinal cut.level (agree.sub _ agree.index)
  obtain_dep ⟨d',_,dd⟩ := emb.inject.1.2.2 d (agree.sub _ agree.index)
  have same := hull.agreement_l Z hw lb.1 lv agree src emb dd map dz trace (fam.trace_l Z seq V) ty
  have high := (same d agree.index _).mpr dz
  have common {D T} (sub : M.MemberSubset D V) (law : Ra_image_union_d π D T) : Ra_image_union_d j D T :=
    fun y => (law y).trans (exists_congr fun x => and_congr_right fun xd =>
      exists_congr fun t => and_congr (same x (sub _ xd) t).symm Iff.rfl)
  obtain_dep ⟨ρ,U,lr,sup,lu,low⟩ := map.initial_limit_l Z pass lb.1 lv lb lv (fun _ h => h)
  have ht' := sup.height_l Z map pass lb lv ht (fun _ h => h) lr lu low
  have span := common (fun _ h => h) low
  have image := common (fun x h => ((ht x).mp h).1) sup
  have uy : M.MemberSubset U Y := by
    intro x xu
    obtain_dep ⟨_,_,T,e,xt⟩ := (span x).mp xu
    exact ty T (emb.inject.1.output_mem_of_pairMember e) x xt
  have oz : M.IsOrdinal ζ := by
    have od := ld.1
    transferₛ from od via map.delta using [dz,k,KP.ord0_delta_l] reading KP.ord0_sat_l
  have zr := (ht' ζ).mpr ⟨low.image_l Z lv map dz,oz⟩
  have small := sup.local_size_l Z lv ht num map dz low lr.1 lu
  refine ⟨high,same,ρ,U,lr,sup,image,lu,ht',low,span,uy,zr,small,?_⟩
  have co := hull.member_cofinal_l Z cut.level emb
  rcases KP.ordinal_trichotomy_l k lb.1 cut.ordinal with eq | lt | gt
  · have vx := ja_value_unique_l K (eq ▸ lv) cut.level
    refine .inl ⟨eq,vx,Z.1.eq_of_same_members U Y fun x => ⟨uy x,fun xy => ?_⟩⟩
    obtain_dep ⟨T,R,tr,xr⟩ := co x xy
    exact (span x).mpr ⟨T,vx.symm ▸ emb.inject.1.input_mem_of_pairMember tr,R,tr,xr⟩
  · have bx := ja_value_ordinals_l K cut.ordinal cut.level b lt
    have vx := ja_value_mem_l K lt lv cut.level
    obtain_dep ⟨r,_,br⟩ := emb.inject.1.2.2 b bx
    obtain_dep ⟨T,_,vt⟩ := emb.inject.1.2.2 V vx
    have full := hull.continuous_l Z hw ld lb lv ht db num cut db emb ty br
    have all := hull.low_image_l Z hw ld lb lv ht db num cut ty emb high vt
    have br' : Rd_entry_d b ρ j :=
      Z.1.eq_of_same_members r ρ (fun x => (full x).trans (image x).symm) ▸ br
    have vu : Rd_entry_d V U j :=
      Z.1.eq_of_same_members T U (fun x => (all x).trans (span x).symm) ▸ vt
    have card := emb.card_l Z src.transitive co br' (cut.cardinal_l Z hw lb lv ht db num bx)
    obtain_dep ⟨A',_,fin⟩ := emb.trace_l Z ty A
    have target := emb.successor_image_l Z fin cut.ordinal cut.level lb lv br' hw ty co db high vu ht num agree
    exact .inr ⟨lt,br',vu,card,target.2.2.2.2⟩
  · exact (KP.mem_irrefl_d k β (cut.above _ gt)).elim

end YesMetaZFC.SetTheory.LargeCardinal
