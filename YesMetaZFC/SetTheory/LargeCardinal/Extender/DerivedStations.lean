import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedSecond

/-! # 正则遗传层中的第二轮取壳

预先放入种子的只有高层指标和整条链的长度。局部后继可以在取完壳、
缩小平稳族后才选定。较早站始终取自缩小后的同一族。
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
variable {N₀ R₀ B₀ B₁ L₁ π₀ F₀ σ₀ L₀ D₁ j₁ σ₁ J' r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

open Ideal

theoremₛ eg_h_second_l (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I μ)
    (rt : M.IsRegularCardinal I ν) (wt : M.mem ω ν) (tm : M.mem ν μ)
    (mc : M.mem μ χ) (high : M.IsRegularCardinal I χ) (hh : H_d I χ W₀)
    (bw : M.MemberSubset B W₀) (ew : M.MemberSubset E W₀) (small : Fc_below_d I ω μ E)
    (ac : M.mem α χ) (ly : InnerModel.Ja_value_d B α Y) (ok : Ra_acceptable_d k B α) :
    ∃ E' T Q L U', M.MemberSubset E E' ∧ Lr_approach_d k ω μ W₀ E' T Q L ∧
      Lr_stations_d k ω μ W₀ B L U' ∧ (∀ i, M.mem i U' → M.IsCofinality I ν i) ∧
      ∀ U, Oc_stationary_d μ U → M.MemberSubset U U' →
        ∃ j H N A σ, M.mem j U ∧ Oc_acc_d U j ∧ Lr_stage_d k ω μ W₀ B L j H N A σ ∧
          Ra_closed_d A N ∧ M.MemberSubset E' H ∧ Lr_stations_d k ω μ W₀ B L U ∧
          ∀ {ζ θ}, M.mem ζ H → M.mem θ H → M.IsLimitOrdinal ζ → M.mem ζ θ →
            Ra_card_d θ Y → Ra_local_size_d ζ θ Y →
            ∃ d b V W β X π S F ρ T₀, Rd_entry_d d ζ σ ∧ Rd_entry_d b θ σ ∧ Rd_entry_d V W σ ∧
              M.IsLimitOrdinal d ∧ M.mem d b ∧ M.IsLimitOrdinal b ∧ InnerModel.Ja_value_d A b V ∧
              Ra_height_d b V ∧ Ra_local_size_d d b V ∧ M.mem b β ∧ Rd_entry_d β α σ ∧
              Rd_entry_d X Y σ ∧ Ra_power_cut_d A b V d β X ∧ Ra_acceptable_d k A β ∧
              Ew_second_d k ω μ W₀ B L U j N A σ b V d W π ζ S F ρ T₀ θ := by
  have wm := reg.isCardinal.1.transitive ν tm _ wt
  have lim := high.isLimitOrdinal
  have oa := lim.1.mem ac
  have wc := lim.1.transitive μ mc _ wm
  have tw := ZF.h_transitive_l I Z hh
  have cw := ra_h_closed_l C hw high hh wc B
  obtainₛ D,add := ⟪E ∪ {α}⟫
  obtainₛ E',top := ⟪D ∪ {μ}⟫
  have dw : M.MemberSubset D W₀ := fun x h =>
    ((add _).mp h).elim (ew x) (fun eq => eq.symm ▸ ZF.h_ordinal_l I Z lim hh ac)
  have sub : M.MemberSubset E' W₀ := fun x h =>
    ((top _).mp h).elim (dw x) (fun eq => eq.symm ▸ ZF.h_ordinal_l I Z lim hh mc)
  have size := (small.insert_l I Z hw add).insert_l I Z hw top
  obtain_dep ⟨T,Q,L,U',chain,st,cf⟩ := lr_h_stations_l C hw reg rt wt tm mc high hh bw
    ((top μ).mpr (.inr rfl)) sub size
  refine ⟨E',T,Q,L,U',fun x h => (top x).mpr (.inl ((add x).mpr (.inl h))),chain,st,cf,?_⟩
  intro U stat uu
  have sel : Lr_stations_d k ω μ W₀ B L U :=
    ⟨stat,fun i h => st.atStage i (uu _ h),fun i h => st.realize i (uu _ h)⟩
  obtain_dep ⟨j,ju,acc⟩ := stat.self_acc_l Z hw wm reg
  obtain_dep ⟨H,N,A,σ,right,cn,_⟩ := sel.realize j ju
  have jm := stat.1 j ju
  have eh := (chain.closed_l Z jm right.1 (acc.limit_l (reg.isCardinal.1.mem jm)) hw).1
  have ah := eh α ((top _).mpr (.inl ((add _).mpr (.inr rfl))))
  refine ⟨j,H,N,A,σ,ju,acc,right,cn,eh,sel,?_⟩
  intro ζ θ zh th lz zt card num
  obtain_dep ⟨ta,_,W,lw,ht,local',old⟩ := card.successor_level_l Z hw lz oa ly zt num ok
  have za := oa.transitive θ ta _ zt
  have wa : M.MemberSubset ω α := fun i iw => oa.transitive ζ za _ (hw.subset_limitOrdinal k lz i iw)
  have yw := ja_h_mem_l C hw lim hh wa ac ly
  obtain_dep ⟨d,b,V,β,X,_,dz,bt,vw,ld,db,lb,lv,hv,sz,lt,ba,xy,cut,_⟩ :=
    right.cut_l Z hw tw cw cn zh th ah lz zt ta lw ht local' old yw
  have tn := right.2.1.1
  have e := spred_s1_of_emb_l I Z hw right.2.2.1
  have map := e.bounded_l k tn tw
  obtain_dep ⟨_,_,_,_,sn,sw,arrow⟩ := e
  have fin := arrow.s0_l.fin_map_l k sn sw tn tw
  obtain_dep ⟨_,_,_,_,_,law⟩ := map.history_l Z fin tn cn cut.ordinal cut.level ba xy
  obtain_dep ⟨π,S,F,ρ,T₀,branch⟩ := eg_second_l C hw high wc hh chain.seq sel ju acc right cn
    bt vw dz ld lb lv hv db sz
  exact ⟨d,b,V,W,β,X,π,S,F,ρ,T₀,dz,bt,vw,ld,db,lb,lv,hv,sz,lt,ba,xy,cut,law.mpr ok,branch⟩

end YesMetaZFC.SetTheory.LargeCardinal
