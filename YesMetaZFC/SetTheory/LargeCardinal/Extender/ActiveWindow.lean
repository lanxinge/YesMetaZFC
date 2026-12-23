import YesMetaZFC.SetTheory.LargeCardinal.Extender.BoundedStar
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ActiveLanguage

/-! # 有界窗口上的整个活动谓词

将序列的旧迹以及两份片段作为有界公式的参数。
所有标号、记录和坐标都在窗口内，因此截面运算可以直接在原层中进行。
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
variable {α β η χ μ l m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}

variable {U W G ξ : M.Domain}

variable (l₀ : M.Models KP) in
private set_predicate Eg_local_d / eg_local_m (ω d b W s G U R S P p) in M using l₀,l₀.1 :=
  ⟪(∃ t ∈ W, ra_tag_sat_l[0] (W,p,t) ∧ t ∈ P) ∨
    ∃ t ∈ W, ra_tag_sat_l[1] (W,p,t) ∧ ∃ ξ ∈ W, ∃ γ ∈ W, ∃ a ∈ W, ∃ x ∈ W,
      (∃ u ∈ W, kpair0_sat_l(u,a,x) ∧ rd_triple0_sat_l(t,ξ,γ,u)) ∧
      Eg_slice_d(ω,d,b,W,s,G,U,R,S,ξ,γ,a,x)⟫

private theoremₛ eg_local_delta_l {l₀} (ω d b W s G U R S P p : Term l₀) :
    (eg_local_m ω d b W s G U R S P p).IsDelta0 :=
  .disj (.existsMem _ (.conj (.existsMem _ (.conj (num0_delta_l ..) (kpair0_delta_l ..))) (.mem ..))) <|
    .existsMem _ <| .conj (.existsMem _ (.conj (num0_delta_l ..) (kpair0_delta_l ..))) <|
      .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
        .conj (.existsMem _ (.conj (kpair0_delta_l ..) (rd_triple0_delta_l ..))) (eg_slice_delta_l ..)

include Z in
private theoremₛ eg_local_iff_l (ob : M.IsOrdinal β) (db : M.mem δ β) (bb : M.MemberSubset b β)
    (clip : ∀ z, M.mem z W → (M.mem z c ↔ M.mem z b))
    (hist : Ra_history_d A s W G) (ht : Ra_height_d δ W) (wx : M.MemberSubset W X)
    (oi : M.IsOrdinal i) (lu : InnerModel.Ja_value_d A i U)
    (out : U = W ∨ ∀ T P, M.MemberSubset U T → Eg_piece_d ω χ F T P → ¬ M.mem P W)
    (left : Eg_piece_d ω χ F U R) (right : Eg_piece_d ω δ F U S)
    (cut : Ra_cut_d A W P) (pw : M.mem p W) :
    Eg_local_d ω d c W s G U R S P p ↔ Eg_mark_d ω A X d b χ β F p := by
  have tw := ja_value_trans_l K (ra_history_sound_l Z hist).1
  have up {n t} (tag : Ra_tag_d n W p t) : Ra_tag_d n X p t :=
    tag.imp fun z h => ⟨wx z h.1,h.2⟩
  have down {n t} (tag : Ra_tag_d n X p t) : M.mem t W ∧ Ra_tag_d n W p t := by
    haveₛ⟨z,_,num,pair⟩ := tag
    obtain ⟨zw,tW⟩ := pair.mem_l M tw pw
    exact ⟨tW,z,zw,num,pair⟩
  have test {ξ γ a x} (iw : M.mem ξ W) (gw : M.mem γ W) :=
    eg_slice_iff_l Z (d := d) (a := a) (x := x) ob db bb clip hist ht oi lu out left right iw gw
  constructor
  · rintro (⟨t,tW,tag,tp⟩ | ⟨t,tW,tag,ξ,iw,γ,gw,a,aw,x,xw,⟨u,_,ax,code⟩,slice⟩)
    · exact .inl ⟨t,wx t tW,up tag,(cut.1 t tp).2⟩
    · exact .inr ⟨t,wx t tW,up tag,ξ,wx _ iw,γ,wx _ gw,a,wx _ aw,x,wx _ xw,⟨u,ax,code⟩,
        (test iw gw).mp slice⟩
  · rintro (⟨t,_,tag,ta⟩ | ⟨t,_,tag,ξ,_,γ,_,a,_,x,_,code,star⟩)
    · obtain ⟨tW,h⟩ := down tag
      exact .inl ⟨t,tW,h,cut.2 t tW ta⟩
    · obtain ⟨tW,h⟩ := down tag
      obtain ⟨iw,gw,aw,xw⟩ := code.mem_l tw tW
      haveₛ⟨u,ax,v,gu,iv⟩ := code
      have uw := (gu.mem_l M tw (iv.mem_l M tw tW).2).2
      exact .inr ⟨t,tW,h,ξ,iw,γ,gw,a,aw,x,xw,⟨u,uw,ax,v,gu,iv⟩,(test iw gw).mpr star⟩

include Z in
theoremₛ Eg_active_d.window_l (ob : M.IsOrdinal β) (lx : InnerModel.Ja_value_d A β X)
    (wx : M.mem ω X) (dx : M.mem d X) (bb : M.mem b β ∨ b = β)
    (db : M.mem δ β) (sb : M.mem s β) (lw : InnerModel.Ja_value_d A s W) (ht : Ra_height_d δ W)
    (oi : M.IsOrdinal i) (lu : InnerModel.Ja_value_d A i U) (ux : M.mem U X)
    (out : U = W ∨ ∀ T P, M.MemberSubset U T → Eg_piece_d ω χ F T P → ¬ M.mem P W)
    (rx : M.mem R X) (left : Eg_piece_d ω χ F U R)
    (sx : M.mem S X) (right : Eg_piece_d ω δ F U S)
    (act : Eg_active_d ω A X d b χ β F H) (dw : M.mem D W) (part : Ra_cut_d H D E) : M.mem E X := by
  have tr := ja_value_trans_l K lx
  have cl := ja_value_closed_l K ob lx
  have wX := ja_value_mem_l K sb lw lx
  have bb' : M.MemberSubset b β := bb.elim (fun h => ob.transitive _ h)
    (fun h => h ▸ fun _ a => a)
  have localBound : ∃ c, M.mem c β ∧ ∀ z, M.mem z W → (M.mem z c ↔ M.mem z b) := by
    rcases bb with h | rfl
    · exact ⟨b,h,fun _ _ => Iff.rfl⟩
    exact ⟨δ,db,fun z zw => ⟨ob.transitive _ db z,fun zb => (ht z).mpr ⟨zw,ob.mem zb⟩⟩⟩
  haveₛ⟨c,cb,clip⟩ := localBound
  have cx := ja_value_ordinals_l K ob lx _ cb
  have sX := ja_value_ordinals_l K ob lx _ sb
  haveₛ⟨P,cut⟩ := ra_cut_exists_l k A W
  have px := cl.2 W wX P cut
  haveₛ⟨G,gx,hist⟩ := ra_history_local_l Z (ob.mem sb) lw wX tr cl
  let φ : Delta0UnarySchema 10 := {
    code := closedₛ set! (p ω d b W s G U R S P) ⟪⌜eg_local_m⌝ₚ(ω, d, b, W, s, G, U, R, S, P, p)⟫
    delta0 := deltaₛ eg_local_delta_l .. }
  let ρ : Env M 10 := ⟨fun j => [ω,d,c,W,s,G,U,R,S,P].get j,fun _ => X⟩
  have sat p : φ.toUnarySchema.denote ρ p ↔ Eg_local_d ω d c W s G U R S P p := readₛ eg_local_sat_l k ..
  haveₛ⟨T,tx,sep⟩ := ja_separation_l Z ob lx (tr _ wX _ dw) φ ρ (by rowₛ)
  have eq : T = E := by
    apply Z.1.eq_of_same_members
    intro p
    apply (sep p).trans
    apply Iff.trans _ ((ra_cut_iff_l.mp part) p).symm
    apply and_congr_right
    intro pd
    have pw := ja_value_trans_l K lw _ dw _ pd
    have sub := tr W wX
    exact (sat p).trans ((eg_local_iff_l Z ob db bb' clip hist ht sub oi lu out left right cut pw).trans
      ((act p).trans (and_iff_right (sub p pw))).symm)
  exact eq ▸ tx

end YesMetaZFC.SetTheory.LargeCardinal
