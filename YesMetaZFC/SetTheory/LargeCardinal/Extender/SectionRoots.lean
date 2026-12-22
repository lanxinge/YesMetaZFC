import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedClosedSection

/-! # 零次商与另一根的共同低层和谓词

两轮复制都只需同一个截面计算。低层 T₀ 可能小于整层 V 的像，
即使如此也同时包含于两根，并包含标记点 ζ。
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
variable {F₀ σ₀ L₀ D₁ j₁ σ₁ J' r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

theoremₛ Ew_section_d.roots_l (tn : M.TransitiveSet N) (tw : M.TransitiveSet W)
    (cn : Ra_closed_d H N) (emb : Spred_s1_emb_d I N H W H' σ)
    (vv : Rd_entry_d V V' σ) (res : M.IsRestrictionOf I π σ V)
    (lv : InnerModel.Ja_value_d H b V) (dv : M.mem d V)
    (low : Ra_image_union_d π V T₀) (sec : Ew_section_d k ω H d b V β X σ ζ F ρ T₀ H' G R Y J j)
    (yy : Rd_entry_d Y₀ Y' σ) (ty : M.TransitiveSet Y₀) (vy : M.MemberSubset V Y₀) :
    ∃ D₀ D' Q, Ra_cut_d H Y₀ D₀ ∧ Ra_cut_d H' Y' D' ∧ Rd_entry_d D₀ D' σ ∧
      Ra_level_d Q Y ∧ Ra_fin_map_d k X H Y Q j ∧
      (∀ x, M.mem x T₀ → (M.mem x H' ↔ M.mem x Q)) ∧ M.MemberSubset Q Y ∧ M.TransitiveSet Y' ∧
      M.MemberSubset T₀ V' ∧ M.MemberSubset T₀ Y' ∧ M.MemberSubset T₀ Y ∧ M.mem ζ T₀ := by
  have big := emb.bounded_l k tn tw
  have outer : Ra_fin_map_d k N H W H' σ := by
    obtain_dep ⟨_,_,_,_,a,b,r⟩ := emb
    exact r.s0_l.fin_map_l k a b tn tw
  obtain_dep ⟨D₀,cut⟩ := ra_cut_exists_l k H Y₀
  obtain_dep ⟨D',_,dd⟩ := big.inject.1.2.2 D₀ (cn.2 _ (big.inject.1.input_mem_of_pairMember yy) _ cut)
  have cut' := outer.cut yy dd cut
  have map := (emb.section_l Z tn tw vv res).1
  have dz := (res.2 d ζ).mpr ⟨dv,(sec.same d dv ζ).mp sec.move⟩
  have ze := low.image_l Z lv map dz
  have ty' : M.TransitiveSet Y' := by
    transferₛ from ty via big.delta using [yy] reading Formula.satisfies_isTransitive_iff
  have vy' : M.MemberSubset V' Y' := by
    transferₛ from vy via big.delta using [vv,yy] reading Formula.satisfies_subset_iff
  have tv := ja_value_trans_l K lv
  have tv' : M.TransitiveSet V' := by
    transferₛ from tv via big.delta using [vv] reading Formula.satisfies_isTransitive_iff
  have sub : M.MemberSubset T₀ V' := by
    intro y yt
    obtain_dep ⟨_,_,v,uv,yv⟩ := (low y).mp yt
    exact tv' v (map.inject.1.output_mem_of_pairMember uv) y yv
  have left : M.MemberSubset T₀ Y' := fun y yt => vy' _ (sub y yt)
  have right : M.MemberSubset T₀ Y := by
    rcases sec.endpoint with ⟨_,_,rfl⟩ | ⟨_,_,_,_,ag⟩
    · exact fun _ h => h
    · exact ag.sub
  obtain_dep ⟨_,Q,_,lev,elem,fin,same⟩ := sec.passive
  have qy : M.MemberSubset Q Y := by
    obtain_dep ⟨_,_,_,_,_,dst,_⟩ := elem
    exact dst.2.1
  exact ⟨D₀,D',Q,cut,cut',dd,lev,fin,same,qy,ty',sub,left,right,ze⟩

end YesMetaZFC.SetTheory.LargeCardinal
