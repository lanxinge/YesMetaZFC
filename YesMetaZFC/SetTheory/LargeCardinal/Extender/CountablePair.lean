import YesMetaZFC.SetTheory.LargeCardinal.Extender.CountablePairRealization
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CountableLift
import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedQuotient

/-! # 从导出零次商同时复制两根

T 是指定的公共点集，包含 δ。两张上图在 T 上同值且值落在低像之并中。
结论同时保留第一根的完整初等性、第二根的有界初等性与真基数，
并将 δ 送至 d。对 T 的大小无需另作假设。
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
variable {L₀ D₁ B₀ B₁ T₁ I₀ I₁ σ₀ σ₁ F₀ F₁ j₁ π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

variable (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I χ) (wc : M.mem ω χ)
    (hh : H_d I χ W) (tn : M.TransitiveSet N) (cl : Rd_closed_d N) (wn : M.mem ω N)
    (closed : ∀ f, Fn0_d ω N f → M.mem f N) (emb : Spred_s1_emb_d I N H W H' σ)
    (vv : Rd_entry_d V V' σ) (res : M.IsRestrictionOf I π σ V)
    (map : Ra_delta_map_d k V V' π) (dz : Rd_entry_d d ζ π)
    (ob : M.IsOrdinal b) (lv : InnerModel.Ja_value_d H b V) (agree : Ra_agree_d d V X)
    (oa : M.IsOrdinal β) (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
    (seq : Fseq_space_d I ω ζ S) (fam : Es_family_d I π d ζ S F)
    (low : Ra_image_union_d π V T₀)
include hw reg wc hh tn cl wn closed emb vv res map dz ob lv agree oa lx acc seq fam low
variable (base : Ew_source_d k ω d ζ X F) (raw : Ew_raw_d ω d ζ X F G R) (col : Wc_map_d G R Y J)
    (diag : Ew_diag_d d ζ J j) (fin : Ra_fin_map_d k X A Y Q j) (co : Ra_cofinal_d Y j)
    (move : Rd_entry_d d ζ j)
include base raw col diag fin co move

theoremₛ Ew_raw_d.pair_l (tu : M.TransitiveSet U) (size : M.CardinalLessOrEqual I U ω)
    (yy : Rd_entry_d Y₀ Y' σ) (pp : Rd_entry_d D₀ D' σ) (up : Spred_emb_d I ω U D Y' D' j₀)
    (sm : M.CardinalLessOrEqual I U' ω) (lev : Ra_level_d B U')
    (m : Ra_fin_map_d k U' B Y Q g) (card : Ra_cards_d U' Y g)
    (dt : M.mem δ T) (mark : Rd_entry_d δ ζ j₀)
    (common : ∀ x, M.mem x T → ∃ y, M.mem y T₀ ∧ Rd_entry_d x y j₀ ∧ Rd_entry_d x y g) :
    ∃ f h, Spred_emb_d I ω U D Y₀ D₀ f ∧ Ra_delta_map_d k U' X h ∧
      Ra_fin_map_d k U' B X A h ∧ Ra_cards_d U' X h ∧ Rd_entry_d δ d f ∧ Rd_entry_d δ d h ∧
      ∀ x, M.mem x T → ∀ y, Rd_entry_d x y f ↔ Rd_entry_d x y h := by
  have dc := ZFC.dc_l I C hw
  have fn : M.IsSetFunctionFromTo I j₀ U Y' := by
    obtain_dep ⟨_,_,_,_,_,_,e⟩ := up
    exact e.1.1
  have sub : M.MemberSubset π σ := by
    intro t h
    obtain_dep ⟨x,y,tag⟩ := res.1 t h
    obtain_dep ⟨_,s,code,mem⟩ := (res.2 x y).mp ⟨t,tag,h⟩
    exact I.unique code tag ▸ mem
  have inc : M.MemberSubset T U := fun x h =>
    (common x h).elim fun _ v => fn.input_mem_of_pairMember v.2.1
  obtain_dep ⟨L,A',B',E,fl,fa,fb,small,rows⟩ :=
    Ra_image_union_d.low_rows_l Z hw dc ob lv map dz agree.small seq low fn size inc ⟨δ,dt⟩ (by
      intro x y xt xy
      obtain_dep ⟨z,zt,xz,_⟩ := common x xt
      exact fn.1.2 x z y xz xy ▸ zt)
  obtain_dep ⟨q,qz,const⟩ := diag move
  obtainₛ E',add := ⟪E ∪ {q}⟫
  have eg : M.MemberSubset E' G := by
    intro p h
    rcases (add p).mp h with pe | rfl
    · exact (raw.node p).mpr ((rows.node p pe).enlarge_l agree.sub agree.sub)
    · exact (col.function.bound_l qz).1
  obtain_dep ⟨D₁,ed,dg,ds,names⟩ := ew_representatives_l Z hw dc col m.inject.1 sm eg
    (ZF.countable_insert_l I Z hw small add)
  have qd := ed q ((add q).mpr (.inr rfl))
  have dx := agree.sub _ agree.index
  obtain_dep ⟨X',R',count,nonempty,yes,read⟩ := raw.diagram_l Z hw oa lx dx base col diag fin co
    (ja_value_closed_l K oa lx) acc dg ds
  obtain_dep ⟨f,e,left,fe,all,sync⟩ := rows.realize_l C hw reg wc hh tn cl wn closed emb
    (ja_value_trans_l K lv) vv tu size yy pp up base.nonempty dc map dz sub seq fam fl fa fb
    count (nonempty ⟨q,qd⟩) yes
  obtain_dep ⟨h,right,keep,eval⟩ := (read e fe all).evaluate_l Z raw dg names m card
  have refl : Ra_agree_d d V V := ⟨agree.index,fun _ h => h,agree.small,fun _ h _ => h⟩
  have old := fam.supports_l Z hw ob lv base.nonempty refl (ja_value_closed_l K ob lv).1 map dz seq
  have trace := fam.trace_l Z seq V
  have match' x (xt : M.mem x T) : ∃ z, Rd_entry_d x z f ∧ Rd_entry_d x z h := by
    obtain_dep ⟨p,y,z,pe,val,xy,pz,xz⟩ := sync x xt
    obtain_dep ⟨v,_,xv,xg⟩ := common x xt
    obtain rfl := fn.1.2 _ _ _ xv xy
    have py := (raw.low_l Z hw ob lv agree oa lx base col map dz old trace (rows.node p pe)).mpr val
    exact ⟨z,xz,(eval xg (ed p ((add p).mpr (.inl pe))) py).mpr pz⟩
  obtain_dep ⟨z,_,dz',dg'⟩ := common δ dt
  obtain rfl := fn.1.2 _ _ _ dz' mark
  have dh := (eval dg' qd qz).mpr (const e fe)
  have ff : M.IsSetFunctionFromTo I f U Y₀ := by
    obtain_dep ⟨_,_,_,_,_,_,a⟩ := left
    exact a.1.1
  obtain_dep ⟨u,du,du'⟩ := match' δ dt
  refine ⟨f,h,left,right.delta_l Z lev (ja_value_trans_l K lx)
    ⟨δ,m.inject.1.input_mem_of_pairMember dg'⟩,right,keep,right.inject.1.1.2 _ _ _ du' dh ▸ du,
    dh,fun x xt y => ?_⟩
  obtain_dep ⟨v,xv,xv'⟩ := match' x xt
  exact ⟨fun xy => ff.1.2 _ _ _ xv xy ▸ xv',fun xy => right.inject.1.1.2 _ _ _ xv' xy ▸ xv⟩

end YesMetaZFC.SetTheory.LargeCardinal
