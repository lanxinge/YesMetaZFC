import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateConstructionTrace
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNameDiagonal

/-! # 自坍塌固定投射层与最小生成参数

设 V 是以 σ 为实际高度的投射层。若 j(U)=V，规范序的单调性给出 U⊆V。
若 U 真小，V 中任意不在 U 的点便界住 U，于是整个名字域能在 σ 以下编号。
单值名字的对角集合排除这一点。再用最小性固定生成参数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}
variable {A' B' C' D' N' T' X' Z₀ J : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 保持无参的旧列读法即可逐段传递构造历史。 -/
theoremₛ Rwc_marker_d.self_l (hs : Spred_d I c X B R) (tr : M.TransitiveSet X)
    (cl : Ra_closed_d B X) (mark : Rwc_marker_d X A B)
    (emb : Spred_s1map_d I c R c R j hs.1 hs.1) : Ra_cut_map_d A A j := by
  haveₛ⟨φ,pr,hc,law⟩ := mark.form_l Z hs tr cl
  intro x y u v xu yv cut
  let N₀ := smdl_structure_l I (R := R) hs.1.2.1
  let η : Env N₀ 2 := envₛ[⟨x,emb.inject.1.input_mem_of_pairMember xu⟩,⟨y,emb.inject.1.input_mem_of_pairMember yv⟩]
  let ξ : Env N₀ 2 := envₛ[⟨u,emb.inject.1.output_mem_of_pairMember xu⟩,⟨v,emb.inject.1.output_mem_of_pairMember yv⟩]
  have pairs : ∀ i, Rd_entry_d (η.bound i).val (ξ.bound i).val j := by rowₛ
  exact (law ξ).mp ((emb.source φ hc pr η ξ pairs).mp ((law η).mpr cut))

variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (ly : Ja_value_d A β Y)
    (hs : Spred_d I c Y B R) (cl : Ra_closed_d B Y) (proj : Ra_pr1_d k ω c Y σ)
    (lg : M.IsLimitOrdinal γ) (lv : Ja_value_d A γ V) (ht : Ra_height_d σ V) (vy : M.mem V Y)
    (od : M.IsOrdinal δ) (ord : Ra_order_value_d A δ Y L)
    (emb : Spred_s1map_d I c R c R j hs.1 hs.1) (aa : Ra_cut_map_d A A j) (uv : Rd_entry_d U V j)
include hw ob ly hs cl proj lg lv ht vy od ord emb aa uv

theoremₛ Rnm_hull_d.fixed_domain_l (sy : M.mem s Y) (gen : Rnm_hull_d k Y B s U Y) : U = V := by
  have ty := ja_value_trans_l K ly
  have m := emb.s0_l I
  have delta : Ra_delta_map_d k Y Y j := ⟨m.inject,fun {_ _} d c => m.base_l I k hs hs ty ty d c⟩
  chaseₛ as uy : M.mem U Y
  haveₛ⟨η,S,oe,order⟩ := ja_order_rep_l Z lg.1 lv
  haveₛ seg := ra_order_inside_l via [K]
  have sub : M.MemberSubset U V := by
    intro x xu
    haveₛ⟨y,_,xy⟩ := m.inject.1.2.2 x (ty U uy x xu)
    have yv := (m.mem_l k hs hs xy uv).mp xu
    rcases delta.nondecreasing_l Z ob ly od ord aa xy with eq | lt
    · exact eq.symm ▸ yv
    · balance [seg.2]
  have wo := (ra_order_coherence_l K oe order).2.1
  refine Z.1.eq_of_same_members U V fun x => ⟨sub x,fun xv => Classical.byContradiction fun out => ?_⟩
  have bound y (yu : M.mem y U) : Rd_entry_d y x S := by
    rcases wo.linear.2.2 y (sub y yu) x xv with eq | lt | gt
    · exact (out (Z.1.eq_of_same_members y x eq ▸ yu)).elim
    · exact lt
    haveₛ⟨x',_,xx⟩ := m.inject.1.2.2 x (seg.1 _ xv)
    haveₛ⟨y',_,yy⟩ := m.inject.1.2.2 y (ty _ uy _ yu)
    have yv := (m.mem_l k hs hs yy uv).mp yu
    have earlier := delta.order_l Z ob ly ob ly od ord od ord aa xx yy ((seg.2 _ _ (sub y yu)).mpr ⟨xv,gt⟩)
    exact (out ((m.mem_l k hs hs xx uv).mpr ((seg.2 _ _ yv).mp earlier).1)).elim
  haveₛ⟨T,_,tv,_,xt,_,_,init⟩ := ja_order_window_l via [lg.1]
  haveₛ⟨E,r,f,_,te,et,rs,fv,inj⟩ := ja_earlier_number_l Z hw lg lv ht tv
  have ry := seg.1 _ ((ht _).mp rs).1
  have ue : M.MemberSubset U E := fun y yu => te _ et _ ((init.2 _ _ xt).mp (bound y yu)).1
  haveₛ⟨g,gy,small⟩ := ja_restrict_injection_l via [seg.1 _ fv]
  exact gen.diagonal_l Z hw ob ly hs cl proj sy uy rs (ty _ ry) gy small

theoremₛ Rnm_hull_d.fixed_generator_l (ss : Rd_entry_d t s j)
    (im : ∀ x, M.mem x Y → ∃ y, M.mem y H ∧ Rd_entry_d x y j)
    (pre : ∀ w, M.mem w T → ∃ v, M.mem v U ∧ Rd_entry_d v w j)
    (hull : Rnm_hull_d k Y B s T H)
    (first : ∀ r, M.mem r Y → Rnm_hull_d k Y B r V Y → s = r ∨ Rd_entry_d s r L) :
    U = V ∧ t = s := by
  have ty := ja_value_trans_l K ly
  have m := emb.s0_l I
  have delta : Ra_delta_map_d k Y Y j := ⟨m.inject,fun {_ _} d c => m.base_l I k hs hs ty ty d c⟩
  have gen := hull.preimage_l Z ty ty hs hs emb ss im pre
  chaseₛ as tt : M.mem t Y
  haveₛ eq := gen.fixed_domain_l via []
  refine ⟨eq,?_⟩
  rcases first t tt (eq ▸ gen) with h | st
  · exact h.symm
  rcases delta.nondecreasing_l Z ob ly od ord aa ss with h | ts
  · exact h
  chaseₛ as sy : M.mem s Y
  have wo := (ra_order_coherence_l K od ord).2.1
  exact (wo.linear.2.1.1 t tt (wo.linear.2.1.2 t tt s sy t tt ts st)).elim

end YesMetaZFC.SetTheory.InnerModel
