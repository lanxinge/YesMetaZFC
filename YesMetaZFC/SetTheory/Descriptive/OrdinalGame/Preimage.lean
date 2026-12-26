import YesMetaZFC.SetTheory.Descriptive.OrdinalGame.Suslin
open scoped YesMetaZFC.Tactic.Slim

/-! # 连续原像的序数博弈

局面 s 在足以固定输出的前 n 位时启用相应长度的节点。
根局面不启用节点。只需把任一见证前缀再延长一步即可保证这一约定。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

set_predicate Os_pair_d / os_pair_m (ω β T q t) in M :=
  ⟪∃ n ∈ ω, Fn0_d(n,ω,q) ∧ Fn0_d(n,β,t) ∧ ∃ y v, Rd_entry_d(y,v,T) ∧ q ⊆ y ∧ t ⊆ v⟫

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Os_open_d / os_open_m (ω β T f s t) in M using J :=
  ⟪(∃ p, p ∈ s) ∧ ∃ q, Os_pair_d(ω,β,T,q,t) ∧ Cov_d(f,q,s)⟫

variable {ω B S C F D X W T β f p Y H R : M.Domain} {b : Bool}
  (base : Baire_d I ω B) (strings : Fseq_space_d I ω ω S)
  (game : Ao_game_d I ω S B X C p F D f W) (tree : Os_rep_d b ω B X β T)
  (letters : Fseq_space_d I ω β Y)
  (read : ∀ s t, Rd_entry_d s t H ↔ M.mem s F ∧ M.mem t Y ∧ Os_open_d I ω β T f s t)

theoremₛ Os_pair_d.forward_l {q t n z} (h : Os_pair_d ω β T q t)
    (ft : M.IsSetFunctionFromTo I t n β) (fz : M.IsSetFunction I z)
    (sub : M.MemberSubset q z) : Os_node_d T n z t := by
  obtain ⟨m,_,fq,ft',y,v,yv,qy,tv⟩ := h
  obtain rfl := ft.2.1.eq Z.1 (fn0_function_l k ft').2.1
  exact ⟨y,v,yv,Alt_same_d.of_prefix_l Z (fn0_function_l k fq) fz sub qy,tv⟩

include base strings game letters read in
theoremₛ os_fiber_l {x P z} (xd : M.mem x D) (xz : Rd_entry_d x z f)
    (fiber : Oa_fiber_d F Y H x P) : Os_section_d I ω β Y T z P := by
  obtain ⟨_,_,_,space,runs,cont,_⟩ := game
  have fx := (runs x).mp xd
  have fz := (base.2 z).mp (cont.1.output_mem_of_pairMember xz)
  refine ⟨fiber.sub_l,fun n hn t ft => (fiber t).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,s,_,sx,st⟩
    obtain ⟨_,_,_,q,qt,cov⟩ := (read s t).mp st
    exact qt.forward_l Z ft fz.1 (cov x z xz sx)
  · rintro ⟨y,v,yv,zy,tv⟩
    obtain ⟨q,fq,qz,_⟩ := ds_prefix_l I Z base.1 fz hn
    have sub := (ds_restrict_iff_l I fq fz.1).mp qz
    obtain ⟨s,hs,sx,cov⟩ := cont.2 x z q xz ((strings q).mpr ⟨n,hn,fq⟩) sub
    obtain ⟨m,hm,fs⟩ := (space s).mp hs
    obtain ⟨a,ha,ma⟩ := fx.2.2 m hm
    obtain ⟨l,u,hl,fu,end'⟩ := ZF.fseq_end_exists_l I Z base.1 hm fs ha
    have ux := ds_append_sub_l I Z.1 fs end' sx ma
    have hu := (space u).mpr ⟨l,hl,fu⟩
    have ty := (letters t).mpr ⟨n,hn,ft⟩
    have mu := (end'.entries_l I Z.1 fs.2.1 m a).mpr (Or.inr ⟨rfl,rfl⟩)
    refine ⟨ty,u,hu,ux,(read u t).mpr ⟨hu,ty,mu.elim (fun q h => ⟨q,h.2⟩),q,
      ⟨n,hn,fn0_of_function_l k fq,fn0_of_function_l k ft,y,v,yv,zy.prefix_l Z fq sub,tv⟩,?_⟩⟩
    exact fun x' z' g ux' => cov x' z' g fun i hi => ux' _ (end'.subset_l I i hi)

include base strings game letters tree in
theoremₛ Os_rep_d.preimage_l (ob : M.IsOrdinal β) (dc : Dc_d I ω) :
    ∃ H R, Oa_rep_d b F Y H R D W := by
  letₛ A := ⟪F ∪ Y⟫
  obtainₛ H,rel,graph := ⟪s, t ∈ A | s ∈ F ∧ t ∈ Y ∧ Os_open_d(ω,β,T,f,s,t)⟫ using I
  have read s t : Rd_entry_d s t H ↔ M.mem s F ∧ M.mem t Y ∧ Os_open_d I ω β T f s t :=
    (graph s t).trans ⟨fun h => h.2.2,fun h => ⟨(hA s).mpr (Or.inl h.1),(hA t).mpr (Or.inr h.2.1),h⟩⟩
  obtain ⟨R,total,order⟩ := ok_relation_l Z base.1 ob letters
  refine ⟨H,R,⟨total,?_,?_⟩,?_⟩
  · intro e empty y _ h
    obtain ⟨_,_,⟨i,hi⟩,_⟩ := (read e y).mp h
    exact empty i hi
  · intro s t y _ ht st hy h
    obtain ⟨_,_,⟨i,hi⟩,q,pair,cov⟩ := (read s y).mp h
    exact (read t y).mpr ⟨ht,hy,⟨i,st _ hi⟩,q,pair,fun x z xz tx => cov x z xz fun p hp => tx _ (st p hp)⟩
  · intro x P xd fiber
    have cont := game.2.2.2.2.2.1
    obtain ⟨z,hz,xz⟩ := cont.1.2.2 x xd
    have fiber' := os_fiber_l Z base strings game letters read xd xz fiber
    have eq : M.mem x W ↔ M.mem z X :=
      (game.2.2.2.2.2.2 x).trans ⟨fun ⟨_,v,xv,hv⟩ => cont.1.1.2 x v z xv xz ▸ hv,fun h => ⟨xd,z,xz,h⟩⟩
    have same : (if b then M.mem x W else ¬ M.mem x W) ↔ (if b then M.mem z X else ¬ M.mem z X) := by
      cases b
      · exact not_congr eq
      · exact eq
    exact same.trans ((tree.2 z hz).trans (fiber'.ill_l Z base.1 letters order dc).symm)

/-- 可以在各自的实数满射基数界下先作表示，比较基数后再合并。 -/
theoremₛ Ao_bound_d.common_l {κ μ} (a : Ao_bound_d I ω B κ) (c : Ao_bound_d I ω B μ) :
    ∃ ν, Ao_bound_d I ω B ν ∧ M.CardinalLessOrEqual I κ ν ∧ M.CardinalLessOrEqual I μ ν := by
  have le {x y} (h : M.MemberSubset x y) : M.CardinalLessOrEqual I x y := ZF.exists_inclusionInjection Z I h
  rcases KP.ordinal_trichotomy_l k a.card.1.1 c.card.1.1 with eq | km | mk
  · subst μ
    exact ⟨κ,a,le (fun _ h => h),le (fun _ h => h)⟩
  · exact ⟨μ,c,le (c.card.1.1.transitive _ km),le (fun _ h => h)⟩
  · exact ⟨κ,a,le (fun _ h => h),le (a.card.1.1.transitive _ mk)⟩

noncomputable defₛ Os_small_d (J : kpair_convention_l.Interpretation M) (b : Bool) (ω B X : M.Domain) : Prop :=
  ∃ κ β T, Ao_bound_d J ω B κ ∧ M.IsOrdinal β ∧ M.CardinalLessOrEqual J β κ ∧ Os_rep_d b ω B X β T

include base strings in
theoremₛ os_games_l {V} (ad : AD_d I) (dc : Dc_d I ω)
    (pos : Os_small_d I true ω B X) (neg : Os_small_d I false ω B X) : Ao_det_d I ω S B V X := by
  intro γ q F D f W game
  obtain ⟨a,β,T,ca,ob,small,g⟩ := pos
  obtain ⟨b,μ,L,cb,om,less,h⟩ := neg
  obtain ⟨c,cc,size⟩ := ao_bound_l Z base game.1 game.2.2.1
  obtain ⟨_,d,ad',bd⟩ := ca.common_l Z cb
  obtain ⟨κ,cap,dk,ck⟩ := d.common_l Z cc
  obtain ⟨Y,words⟩ := ZF.fseq_space_exists_l I Z base.1 β
  obtain ⟨Y',words'⟩ := ZF.fseq_space_exists_l I Z base.1 μ
  obtain ⟨_,_,left⟩ := g.preimage_l Z base strings game words ob dc
  obtain ⟨_,_,right⟩ := h.preimage_l Z base strings game words' om dc
  exact oa_det_l Z cap ad dc game.1 game.2.1 game.2.2.2.1 game.2.2.2.2.1 (size.comp_l Z ck)
    (cap.finite_l Z ((small.comp_l Z ad').comp_l Z dk) words)
    (cap.finite_l Z ((less.comp_l Z bd).comp_l Z dk) words') left right

end YesMetaZFC.SetTheory.Descriptive
