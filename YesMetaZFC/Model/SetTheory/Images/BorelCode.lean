import YesMetaZFC.Model.SetTheory.Images.OrdinalGame
import YesMetaZFC.SetTheory.Descriptive.Tree.TreeWellFounded
open scoped YesMetaZFC.Tactic.Slim

/-! # 序数地址码的下传和求值的绝对性

给定地址字母表及叶标签域，两张关系图和两个节点集都属于小集合的幂集。
先按图下传，再由良基性和节点等式逐个读出真值。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (hM : M.Models ZF) (hN : N.Models ZF)
  (e : M.Domain → N.Domain) (ei : Function.Injective e)
  (ef : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
local_alias "I" => kp_pair_l (ZF.modelsKP hM)
local_alias "J" => kp_pair_l (ZF.modelsKP hN)
include hM hN ei ef

theoremₛ wf_rel_pull_l {T R} (wf : Wf_rel_d (e T) (e R)) : Wf_rel_d T R := by
  rintro Y sub ⟨x,hx⟩
  obtain ⟨a,ha,first⟩ := wf (e Y) ((image_subset_iff_l e ei ef).mpr sub) ⟨e x,(image_member_l e ei ef).mpr hx⟩
  obtain ⟨b,hb,rfl⟩ := (ef Y a).mp ha
  exact ⟨b,hb,fun c hc cb => first (e c) ((image_member_l e ei ef).mpr hc)
    ((image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP hM)) hN.1 c b R).mp cb)⟩

theoremₛ step_image_iff_l {ω ξ D s t} (hw : M.IsOmega ω) (fs : Fseq_space_d I ω ξ D)
    (hs : M.mem s D) (ht : M.mem t D) : Step_d I ω s t ↔ Step_d J (e ω) (e s) (e t) := by
  have clock := image_omega_kp_l e ei ef hM (ZF.modelsKP hN) hw
  have lifted := image_fseq_l hM hN e ei ef hw clock fs
  rw [← tb_step_l hM hw fs hs ht,← tb_step_l hN clock lifted
    ((image_member_l e ei ef).mpr hs) ((image_member_l e ei ef).mpr ht)]
  transferₛ via [delta0_image_l e ei ef] using [ZF.modelsKP hM,ZF.modelsKP hN,hM.1,hN.1] reading tb_step_sat_l

theoremₛ Btree_d.pull_l {ω ξ D S T R A F}
    (hw : M.IsOmega ω) (fs : Fseq_space_d I ω ξ D)
    (data : Btree_d J (e ω) (e D) (e S) (e T) (e R) (e A) (e F)) : Btree_d I ω D S T R A F := by
  have mem x y := image_member_l e ei ef (a := x) (b := y)
  have entry := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP hM)) hN.1
  have pull x y (rel : ∀ z, N.mem z (e x) → ∃ a b, KPair_d N z a b) (hy : M.mem y x) :
      ∃ a b, KPair_d M y a b := by
    obtain ⟨a,b,p⟩ := rel (e y) ((mem _ _).mpr hy)
    obtain ⟨u,v,h,_⟩ := image_kpair_pull_l (ZF.modelsKP hM) hN.1 e ei ef p
    exact ⟨u,v,h⟩
  have sub := (image_subset_iff_l e ei ef).mp data.tree.1
  refine ⟨⟨sub,?_⟩,⟨fun y => pull R y data.edges.1,?_⟩,wf_rel_pull_l hM hN e ei ef data.wf,?_,
    (image_subset_iff_l e ei ef).mp data.neg_sub,⟨fun y => pull F y data.leaf_fn.1,?_⟩,?_,?_⟩
  · intro s hs t ht st
    exact (mem t T).mp (data.tree.2 _ ((mem _ _).mpr hs) _ ((mem _ _).mpr ht)
      ((image_subset_iff_l e ei ef).mpr st))
  · intro s t
    refine (entry t s R).trans ((data.edges.2 _ _).trans ?_)
    rw [mem,mem]
    exact and_congr_right fun hs => and_congr_right fun ht =>
      (step_image_iff_l hM hN e ei ef hw fs (sub _ hs) (sub _ ht)).symm
  · obtain ⟨z,hz,h⟩ := data.root
    obtain ⟨a,ha,rfl⟩ := (ef T z).mp h
    exact ⟨a,fun y hy => hz (e y) ((mem _ _).mpr hy),ha⟩
  · intro a b c ab ac
    exact ei (data.leaf_fn.2 _ _ _ ((entry a b F).mp ab) ((entry a c F).mp ac))
  · intro a s h
    obtain ⟨ha,hs,neg,leaf⟩ := data.leaf _ _ ((entry a s F).mp h)
    exact ⟨(mem _ _).mp ha,(mem _ _).mp hs,fun n => neg ((mem _ _).mpr n),
      fun b hb ba => leaf _ ((mem _ _).mpr hb) ((entry b a R).mp ba)⟩
  · intro a ha
    obtain ⟨b,hb,ba,one⟩ := data.neg (e a) ((mem _ _).mpr ha)
    obtain ⟨d,hd,rfl⟩ := (ef T b).mp hb
    exact ⟨d,hd,(entry d a R).mpr ba,
      fun c hc ca => ei (one (e c) ((mem _ _).mpr hc) ((entry c a R).mp ca))⟩

end YesMetaZFC.SetTheory.Descriptive

namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (hM : M.Models ZF) (hN : N.Models ZF)
  (e : M.Domain → N.Domain) (ei : Function.Injective e)
  (ef : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
local_alias "I" => kp_pair_l (ZF.modelsKP hM)
local_alias "J" => kp_pair_l (ZF.modelsKP hN)
include hM hN ei ef

theoremₛ Bsem_d.image_l {T R A F x V} (val : Bsem_d I T R A F x V) :
    Bsem_d J (e T) (e R) (e A) (e F) (e x) (e V) := by
  obtain ⟨L,U,lit,uni,sub,rule⟩ := val
  have mem x y := image_member_l e ei ef (a := x) (b := y)
  have edge := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP hM)) hN.1
  have label a s (h : Entry_d N (e a) s (e F)) : ∃ b, Rd_entry_d a b F ∧ e b = s := by
    obtain ⟨c,d,cd,eq,rfl⟩ := image_entry_pull_l (ZF.modelsKP hM) hN.1 e ei ef h
    exact ⟨d,ei eq ▸ cd,rfl⟩
  have step a : Br_step_d T R L A U V a ↔ Br_step_d (e T) (e R) (e L) (e A) (e U) (e V) (e a) := by
    refine or_congr (mem _ _).symm (or_congr (and_congr (mem _ _).symm ⟨?_,?_⟩)
      (and_congr (mem _ _).symm ⟨?_,?_⟩))
    · intro h b hb ba bv
      obtain ⟨c,hc,rfl⟩ := (ef T b).mp hb
      exact h c hc ((edge c a R).mpr ba) ((mem _ _).mp bv)
    · exact fun h b hb ba bv => h _ ((mem _ _).mpr hb) ((edge _ _ _).mp ba) ((mem _ _).mpr bv)
    · rintro ⟨b,hb,ba,bv⟩
      exact ⟨e b,(mem _ _).mpr hb,(edge _ _ _).mp ba,(mem _ _).mpr bv⟩
    · rintro ⟨b,hb,ba,bv⟩
      obtain ⟨c,hc,rfl⟩ := (ef T b).mp hb
      exact ⟨c,hc,(edge c a R).mpr ba,(mem _ _).mp bv⟩
  refine ⟨e L,e U,fun a => ⟨?_,?_⟩,fun a => ⟨?_,?_⟩,(image_subset_iff_l e ei ef).mpr sub,?_⟩
  · intro ha
    obtain ⟨b,hb,rfl⟩ := (ef L a).mp ha
    obtain ⟨ht,s,bs,sx⟩ := (lit b).mp hb
    exact ⟨(mem _ _).mpr ht,e s,(edge _ _ _).mp bs,(image_subset_iff_l e ei ef).mpr sx⟩
  · rintro ⟨ht,s,as',sx⟩
    obtain ⟨b,hb,rfl⟩ := (ef T a).mp ht
    obtain ⟨c,bc,rfl⟩ := label b s as'
    exact (mem b L).mpr ((lit b).mpr ⟨hb,c,bc,(image_subset_iff_l e ei ef).mp sx⟩)
  · intro ha
    obtain ⟨b,hb,rfl⟩ := (ef U a).mp ha
    obtain ⟨ht,neg,none⟩ := (uni b).mp hb
    refine ⟨(mem _ _).mpr ht,fun h => neg ((mem _ _).mp h),?_⟩
    rintro ⟨s,bs⟩
    obtain ⟨c,bc,_⟩ := label b s bs
    exact none ⟨c,bc⟩
  · rintro ⟨ht,neg,none⟩
    obtain ⟨b,hb,rfl⟩ := (ef T a).mp ht
    exact (mem b U).mpr ((uni b).mpr ⟨hb,fun h => neg ((mem _ _).mpr h),
      fun ⟨s,bs⟩ => none ⟨e s,(edge b s F).mp bs⟩⟩)
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := (ef T a).mp ha
    exact (mem _ _).trans ((rule b hb).trans (step b))

/-- 小模型中打包的码和上方原码的根值完全一致。 -/
theoremₛ bsat_image_l {ω D S c T R A F d}
    (pack : Bpack_d I c T R A F) (tree : Btree_d I ω D S T R A F)
    (outer : Bpack_d J d (e T) (e R) (e A) (e F)) (big : Btree_d J (e ω) (e D) (e S) (e T) (e R) (e A) (e F))
    (x : M.Domain) : Bsat_d I ω D S c x ↔ Bsat_d J (e ω) (e D) (e S) d (e x) := by
  obtain ⟨z,empty,_⟩ := tree.root
  obtain ⟨V,val,_⟩ := bsem_exists_unique_l I hM tree.wf A F x
  have hz y (h : N.mem y (e z)) : False := by
    obtain ⟨t,ht,_⟩ := (ef z y).mp h
    exact empty t ht
  exact (bsat_root_l I hM pack tree val empty).trans ((image_member_l e ei ef).symm.trans
    (bsat_root_l J hN outer big (val.image_l hM hN e ei ef) hz).symm)

end YesMetaZFC.SetTheory.Descriptive

namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (hM : M.Models ZF) (hN : N.Models ZF)
  (e : M.Domain → N.Domain) (ei : Function.Injective e)
  (ef : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
local_alias "I" => kp_pair_l (ZF.modelsKP hM)
local_alias "J" => kp_pair_l (ZF.modelsKP hN)
include ei ef

theoremₛ Ao_bound_d.relation_l {ω B κ} (space : Baire_d J (e ω) (e B)) (ad : AD_d J)
    (b : Ao_bound_d I ω B κ) {X Y} (sx : M.CardinalLessOrEqual I X κ) (sy : M.CardinalLessOrEqual I Y κ)
    {R} (rel : ∀ z, N.mem z R → ∃ x y, KPair_d N z x y)
    (typed : ∀ x y, Rd_entry_d x y R → N.mem x (e X) ∧ N.mem y (e Y)) :
    ∃ U, e U = R := by
  letₛ P := ⟪X × Y⟫ using I
  have prod : N.IsCartesianProduct J (e P) (e X) (e Y) := image_product_l e ei ef hP
  refine b.subset_l hM hN e ei ef space ad (b.product_l hM sx sy hP) (fun z hz => ?_)
  obtain ⟨x,y,code⟩ := rel z hz
  obtain ⟨hx,hy⟩ := typed x y ⟨z,code,hz⟩
  exact (prod z).mpr ⟨x,hx,y,hy,code⟩

/-- 给定的旧地址字母表能嵌入实数满射序数时，整棵码树都能下传。 -/
theoremₛ Ao_bound_d.borel_l {ω B κ} (space : Baire_d J (e ω) (e B)) (ad : AD_d J)
    (b : Ao_bound_d I ω B κ) {ξ D S d}
    (size : M.CardinalLessOrEqual I ξ κ) (fs : Fseq_space_d I ω ξ D) (nat : Fseq_space_d I ω ω S)
    (code : Bcode_d J (e ω) (e D) (e S) d) :
    ∃ c, Bcode_d I ω D S c ∧ ∀ x, Bsat_d I ω D S c x ↔ Bsat_d J (e ω) (e D) (e S) d (e x) := by
  obtain ⟨T,R,A,F,pack,tree⟩ := code
  have small := b.finite_l hM size fs
  have count := b.finite_l hM b.card.2 nat
  have sub := tree.tree.1
  obtain ⟨T',rfl⟩ := b.subset_l hM hN e ei ef space ad small sub
  obtain ⟨A',rfl⟩ := b.subset_l hM hN e ei ef space ad small
    (X := A) (fun z hz => sub z (tree.neg_sub z hz))
  obtain ⟨R',rfl⟩ := b.relation_l hM hN e ei ef space ad small small tree.edges.1 (fun x y edge => by
    obtain ⟨hy,hx,_⟩ := (tree.edges.2 y x).mp edge
    exact ⟨sub x hx,sub y hy⟩)
  obtain ⟨F',rfl⟩ := b.relation_l hM hN e ei ef space ad small count tree.leaf_fn.1 (fun x y h =>
    ⟨sub x (tree.leaf x y h).1,(tree.leaf x y h).2.1⟩)
  have lower := tree.pull_l hM hN e ei ef b.base.1 fs
  obtain ⟨c,hc⟩ := bpack_exists_l I T' R' A' F'
  exact ⟨c,⟨T',R',A',F',hc,lower⟩,bsat_image_l hM hN e ei ef hc lower pack tree⟩

theoremₛ ib_bounded_pull_l {ω B κ S X} (space : Baire_d J (e ω) (e B)) (ad : AD_d J)
    (b : Ao_bound_d I ω B κ) (nat : Fseq_space_d I ω ω S)
    {ξ D d} (ord : M.IsOrdinal ξ) (size : M.CardinalLessOrEqual I ξ κ)
    (fs : Fseq_space_d J (e ω) (e ξ) D) (code : Bcode_d J (e ω) D (e S) d)
    (value : Bden_d J (e ω) D (e S) (e B) d (e X)) : Ib_d I ω S B X := by
  obtain ⟨A,fa⟩ := ZF.fseq_space_exists_l I hM b.base.1 ξ
  have moved := image_fseq_l hM hN e ei ef b.base.1 space.1 fa
  have eq := hN.1.eq_of_same_members D (e A) fun s => (fs s).trans (moved s).symm
  subst D
  obtain ⟨c,valid,eval⟩ := b.borel_l hM hN e ei ef space ad size fa nat code
  exact ⟨ξ,A,c,ord,fa,valid,fun x => (image_member_l e ei ef).symm.trans
    ((value (e x)).trans (and_congr (image_member_l e ei ef) (eval x).symm))⟩

end YesMetaZFC.SetTheory.Descriptive
