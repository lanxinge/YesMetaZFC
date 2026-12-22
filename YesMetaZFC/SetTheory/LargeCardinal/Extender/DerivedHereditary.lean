import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedClosedSection

/-! # 可接受层的内部后继与壳导出长商

在 Hχ 中选取可数闭初等壳，严格移动指定的 ζ。
原可接受层的逆像给出一个严格超过共同低层的作用段。
同一测度也可作用在壳外的其他段，只需它们满足相同的幂集截断。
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
variable {π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

theoremₛ eg_h_derived_l (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I χ)
    (hh : H_d I χ W) (inf : M.IsInfiniteCardinal I ω ν) (pow : M.IsPowerSetOf P ν)
    (large : ¬ M.CardinalLessOrEqual I ζ P) (lz : M.IsLimitOrdinal ζ)
    (bw : M.MemberSubset B W) (aw : M.MemberSubset A W) (small : M.CardinalLessOrEqual I A ν)
    (ac : M.mem α χ) (ly : InnerModel.Ja_value_d B α Y) (acc : Ra_acceptable_d k B α)
    (zt : M.mem ζ θ) (card : Ra_card_d θ Y) (num : Ra_local_size_d ζ θ Y) :
    ∃ N D σ H d b V U β X π S F ρ T,
      M.TransitiveSet N ∧ Ra_closed_d D N ∧ M.mem ω N ∧ (∀ f, Fn0_d ω N f → M.mem f N) ∧
      Spred_emb_d I ω N D W B σ ∧ M.IsSetBijectionFromTo I σ N H ∧
      M.MemberSubset A H ∧ M.MemberSubset H W ∧ M.CardinalLessOrEqual I N P ∧
      M.mem ω d ∧ M.mem d ζ ∧ Rd_entry_d d ζ σ ∧ Rd_entry_d b θ σ ∧ Rd_entry_d V U σ ∧
      M.IsLimitOrdinal d ∧ M.mem d b ∧ M.IsLimitOrdinal b ∧ InnerModel.Ja_value_d D b V ∧
      Ra_height_d b V ∧ Ra_local_size_d d b V ∧
      M.mem b β ∧ Rd_entry_d β α σ ∧ Rd_entry_d X Y σ ∧ Ra_power_cut_d D b V d β X ∧ Ra_acceptable_d k D β ∧
      M.IsRestrictionOf I π σ V ∧ Fseq_space_d I ω ζ S ∧ Es_family_d I π d ζ S F ∧
      Ra_delta_map_d k V U π ∧ Ra_fin_map_d k V D U B π ∧ M.IsLimitOrdinal ρ ∧
      Ra_image_union_d π b ρ ∧ Ra_image_union_d π V T ∧ InnerModel.Ja_value_d B ρ T ∧
      Ra_height_d ρ T ∧ Ra_local_size_d ζ ρ T ∧
      ∀ {γ Q}, Ra_power_cut_d D b V d γ Q →
        ∃ G R L J j, Ew_section_d k ω D d b V γ Q σ ζ F ρ T B G R L J j := by
  have lim := reg.isLimitOrdinal
  have oa := lim.1.mem ac
  obtain_dep ⟨ta,_,U,lu,ht,local',old⟩ := card.successor_level_l Z hw lz oa ly zt num acc
  have za := oa.transitive θ ta _ zt
  have tc := lim.1.transitive α ac _ ta
  have wa : M.MemberSubset ω α := fun i iw => oa.transitive ζ za _ (hw.subset_limitOrdinal k lz i iw)
  have yw := ja_h_mem_l C hw lim hh wa ac ly
  have aW := ZF.h_ordinal_l I Z lim hh ac
  obtainₛ A',add := ⟪A ∪ {α}⟫
  have sub : M.MemberSubset A' W := fun x h => ((add x).mp h).elim (aw x) (fun e => e.symm ▸ aW)
  obtain_dep ⟨N,D,σ,H,d,b,V,tn,cn,wn,closed,emb,bij,ah,hw',np,wd,dz,move,bt,vu,ld,db,lb,lv,hv,size⟩ :=
    ra_h_omega_level_l C hw reg hh inf pow large lz bw sub (ZF.infinite_insert_l I Z hw inf small add)
      tc zt lu ht local'
  have tw := ZF.h_transitive_l I Z hh
  have e := spred_s1_of_emb_l I Z hw emb
  have map := e.bounded_l k tn tw
  have fixed := map.omega_l k Z hw wn
  have wz : M.mem ω ζ := by
    transferₛ from wd via map.delta using [fixed,move] reading Formula.satisfies_mem_iff
  have zc := lim.1.transitive θ tc _ zt
  have wc := lim.1.transitive ζ zc _ wz
  have cw := ra_h_closed_l C hw reg hh wc B
  obtain_dep ⟨β,_,ba⟩ := bij.2 α (ah _ ((add α).mpr (.inr rfl)))
  obtain_dep ⟨X,lt,xy,cut⟩ := e.power_preimage_l Z tn tw cn cw move bt vu ba ta old yw
  have ok : Ra_acceptable_d k D β := by
    obtain_dep ⟨_,_,_,_,sn,sw,arrow⟩ := e
    have fin := arrow.s0_l.fin_map_l k sn sw tn tw
    obtain_dep ⟨_,_,_,_,_,law⟩ := map.history_l Z fin tn cn cut.ordinal cut.level ba xy
    exact law.mpr acc
  have lines f (ff : Fn0_d ω ζ f) := ZFC.h_function_l C hw reg wc hh
    (ZF.h_ordinal_l I Z lim hh wc) (fn0_function_l k (ff.mono_target_l (tw ζ (ZF.h_ordinal_l I Z lim hh zc))))
  obtain_dep ⟨π,S,F,ρ,T,results⟩ := eg_closed_section_l Z hw (ZFC.dc_l I C hw)
    tn tw cn.1 wn e closed lines move vu ld lb lv hv db size
  exact ⟨N,D,σ,H,d,b,V,U,β,X,π,S,F,ρ,T,tn,cn,wn,closed,emb,bij,
    fun x h => ah _ ((add x).mpr (.inl h)),hw',np,wd,dz,move,bt,vu,ld,db,lb,lv,hv,size,
    lt,ba,xy,cut,ok,results⟩

end YesMetaZFC.SetTheory.LargeCardinal
