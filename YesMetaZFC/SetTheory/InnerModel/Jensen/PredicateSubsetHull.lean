import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCoreGeneration
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaRange
import YesMetaZFC.SetTheory.FinitaryHullCardinal

/-! # 子集谓词下的凝聚

若 F 的成员是 κ 的子集或 κ 上的有序对，固定 κ 及其元素的坍塌会保留整个谓词迹。
因此每个出现在 J[F] 中的 κ 的子集都落在同一层次的小初段内。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

section Low
variable (Z : M.Models ZF) {κ X U c R Y V d S j : M.Domain}
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (sx : Spred_d I c X U R) (sy : Spred_d I d Y V S)
  (g : Spred_s0map_d I c R d S j sx.1 sy.1)
  (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
  (fix : ∀ x, M.mem x κ → Rd_entry_d x x j)
include fix g tx ty

theoremₛ Spred_s0map_d.low_subset_l {A B} (kk : Rd_entry_d κ κ j)
    (ab : Rd_entry_d A B j) (sub : M.MemberSubset A κ ∨ M.MemberSubset B κ) : A = B := by
  have test := g.subset_l I k sx sy tx ty ab kk
  have ak := sub.elim id test.mpr
  have bk := test.mp ak
  exact Z.1.eq_of_same_members A B fun x =>
    ⟨fun h => (g.mem_l k sx sy (fix x (ak x h)) ab).mp h,
      fun h => (g.mem_l k sx sy (fix x (bk x h)) ab).mpr h⟩

/-- 由两个固定序数形成的有序对也有逐点固定的原像。 -/
theoremₛ Spred_s0map_d.low_pair_l {q x y} (cl : Rd_closed_d X)
    (xk : M.mem x κ) (yk : M.mem y κ) (xy : KPair_d M q x y) : Rd_entry_d q q j := by
  have xx := fix x xk
  have yy := fix y yk
  have qx := cl .opair x y x (g.inject.1.input_mem_of_pairMember xx) (g.inject.1.input_mem_of_pairMember yy)
    (g.inject.1.input_mem_of_pairMember xx) q (rd_opair_value_l Z.1 xy)
  obtain_dep ⟨p, _, qp⟩ := g.inject.1.2.2 q qx
  have eq := kpair_unique_l M Z.1 ((g.kpair_l k sx sy tx ty xx yy qp).mp xy) xy
  exact eq ▸ qp

theoremₛ Spred_s0map_d.low_relation_l {A B Q} (cl : Rd_closed_d X)
    (sq : M.IsCartesianProduct I Q κ κ) (ab) (sub : M.MemberSubset B Q) : A = B := by
  have pair q (hq : M.mem q Q) : Rd_entry_d q q j := by
    obtain_dep ⟨x,xk,y,yk,xy⟩ := (sq q).mp hq
    exact g.low_pair_l Z sx sy tx ty fix cl xk yk xy
  apply Z.1.eq_of_same_members
  intro z
  constructor
  · intro za
    obtain_dep ⟨w, _, zw⟩ := g.inject.1.2.2 z (tx A (g.inject.1.input_mem_of_pairMember ab) z za)
    have wb := (g.mem_l k sx sy zw ab).mp za
    exact (g.inject.2 z w w zw (pair w (sub w wb))).symm ▸ wb
  · intro zb
    balance [Iff.mpr, g.mem_l, pair, sub]

end Low

variable (Z : M.Models ZFC)
local_alias "z" => ZFC.models_zf_l Z
local_alias "k" => ZF.modelsKP z
local_alias "I" => kp_pair_l k

/-- 第一核与偏 Skolem 壳等势，给种子加一个参数不增加无限基数界。 -/
theoremₛ Ra_c1_d.bound_l {ω μ A α C ρ p H B D j b}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ)
    (core : Ra_c1_d k ω A α C ρ p H B D j b) (small : M.CardinalLessOrEqual I ρ μ) :
    M.CardinalLessOrEqual I B μ := by
  obtain_dep ⟨T, β, L, insert, oβ, order, hull⟩ := core.hull
  obtain_dep ⟨_, _, _, _, fn, _, _, _, _, _, _, closed⟩ := hull.chain_l z hw oβ order
  have tμ := ZF.infinite_insert_l I z hw inf small insert
  obtain_dep ⟨_, hq⟩ := ZFC.fc_hull_bound_l I Z hw inf fn inf.2 tμ closed
  exact ZF.exists_compositionInjection z I core.range.1 hq

section
variable (z₀ : M.Models ZF)
local_alias "k₀" => ZF.modelsKP z₀
local_alias "I₀" => kp_pair_l k₀

/-- 先在 ZF 中取得保留低位参数的第一核。选择公理只在随后估算大小时使用。 -/
theoremₛ ja_subset_core_l {ω κ F a X A}
    (hw : M.IsOmega ω) (ok : M.IsOrdinal κ)
    (pred : ∀ x, M.mem x F → M.MemberSubset x κ ∨
      ∃ i, M.mem i κ ∧ ∃ l, M.mem l κ ∧ KPair_d M x i l)
    (oa : M.IsOrdinal a) (lev : Ja_value_d F a X) (kx : M.mem κ X)
    (ax : M.mem A X) (ak : M.MemberSubset A κ ∨
      ∃ Q, M.IsCartesianProduct I₀ Q κ κ ∧ M.MemberSubset A Q) :
    ∃ b B, M.IsOrdinal b ∧ M.MemberSubset b a ∧ Ja_value_d F b B ∧
      M.mem κ B ∧ M.mem A B ∧
      ∃ s, M.SuccessorOf s κ ∧ Ra_generated_d k₀ ω F B s A ∧
        ∃ P H D j, Ra_c1_d k₀ ω P a X s A H B D j b := by
  let K := ZF.models_kpi_l z₀
  obtain_dep ⟨s, os, ks⟩ := KP.ordinal_successor_l k₀ ok
  have seed x : M.mem x s ↔ M.mem x κ ∨ x = κ :=
    (ks x).trans (or_congr Iff.rfl ⟨z₀.1.eq_of_same_members x κ, fun e => e ▸ fun _ => Iff.rfl⟩)
  have tr := ja_value_trans_l K lev
  have sub : M.MemberSubset s X := fun x hx =>
    ((seed x).mp hx).elim (tr κ kx x) (fun eq => eq.symm ▸ kx)
  obtain_dep ⟨P, cut⟩ := ra_cut_exists_l k₀ F X
  obtain_dep ⟨c, R, src⟩ := spred_exists_l I₀ z₀ ⟨κ, kx⟩ (fun x hx => (cut.1 x hx).1)
  obtain_dep ⟨H, B, D, j, b, core⟩ := ra_c1_exists_l z₀ hw oa
    (ja_value_trace_l K oa lev cut) src os.transitive sub ax
  obtain_dep ⟨e, Q, c', R', dst, src', f⟩ := core.embedding
  obtain ⟨rfl, rfl⟩ := spred_unique_l I₀ z₀.1 src src'
  obtain ⟨ob, lb, ba⟩ := core.level
  have g := f.s0_l I₀
  have kk := core.fixed κ ks.predecessor_mem
  have fix x (hx : M.mem x κ) := core.fixed x ((seed x).mpr (.inl hx))
  have tb := ja_value_trans_l K lb
  have same {x y} (xy : Rd_entry_d x y j) := g.low_subset_l z₀ dst src tb tr fix kk xy
  have pair {p} (hp : ∃ i, M.mem i κ ∧ ∃ l, M.mem l κ ∧ KPair_d M p i l) :
      Rd_entry_d p p j := by
    obtain_dep ⟨_,ik,_,lk,tag⟩ := hp
    exact g.low_pair_l z₀ dst src tb tr fix (ja_value_closed_l K ob lb).1 ik lk tag
  have agree x (xb : M.mem x B) : M.mem x D ↔ M.mem x F := by
    obtain_dep ⟨y, yx, xy⟩ := g.inject.1.2.2 x xb
    have read := (g.pred_l k₀ dst src xy).trans
      ((ra_cut_iff_l.mp cut y).trans (and_iff_right yx))
    refine read.trans ⟨fun yf => ?_, fun xf => ?_⟩
    · have eq : x = y := (pred y yf).elim (fun h => same xy (.inr h))
        (fun h => g.inject.2 x y y xy (pair h))
      exact eq.symm ▸ yf
    · have eq : x = y := (pred x xf).elim (fun h => same xy (.inl h))
        (fun h => g.inject.1.1.2 x x y (pair h) xy)
      exact eq ▸ xf
  have levB := ja_value_congr_l K ob lb agree
  have cb : Ra_cut_d F B D := ⟨fun x xd => ⟨dst.2.1 x xd, (agree x (dst.2.1 x xd)).mp xd⟩,
    fun x xb => (agree x xb).mpr⟩
  obtain_dep ⟨u, _, _, β, L, T, _, _, ua, add, oβ, ord, gen⟩ := core.generated_l z₀ hw oa
    (ja_value_trace_l K oa lev cut) src
  have eq : u = A := by
    rcases ak with sub | ⟨Q, sq, sub⟩
    · exact same ua (.inr sub)
    · balance [g.low_relation_l z₀, (ja_value_closed_l K ob lb).1]
  subst u
  exact ⟨b, B, ob, ba, levB, core.range.1.1.input_mem_of_pairMember kk,
    core.range.1.1.input_mem_of_pairMember ua,s,ks,⟨D,β,L,T,cb,oβ,ord,add,gen⟩,P,H,D,j,core⟩

end

theoremₛ ja_subset_hull_l {ω μ κ F a X A}
    (hw inf)
    (ok : M.IsOrdinal κ) (small : M.CardinalLessOrEqual I κ μ)
    (pred : ∀ x, M.mem x F → M.MemberSubset x κ ∨
      ∃ i, M.mem i κ ∧ ∃ l, M.mem l κ ∧ KPair_d M x i l)
    (oa : M.IsOrdinal a) (lev : Ja_value_d F a X) (kx : M.mem κ X)
    (ax : M.mem A X) (ak : M.MemberSubset A κ ∨
      ∃ Q, M.IsCartesianProduct I Q κ κ ∧ M.MemberSubset A Q) :
    ∃ b B, M.IsOrdinal b ∧ M.MemberSubset b a ∧ Ja_value_d F b B ∧
      M.mem κ B ∧ M.mem A B ∧ M.CardinalLessOrEqual I B μ ∧
      ∃ s, M.SuccessorOf s κ ∧ Ra_generated_d k ω F B s A := by
  obtain_dep ⟨b,B,ob,ba,lb,kb,ab,s,ks,gen,_,_,_,_,core⟩ :=
    ja_subset_core_l z hw ok pred oa lev kx ax ak
  have seed x : M.mem x s ↔ M.mem x κ ∨ x = κ :=
    (ks x).trans (or_congr Iff.rfl ⟨z.1.eq_of_same_members x κ,fun e => e ▸ fun _ => Iff.rfl⟩)
  exact ⟨b,B,ob,ba,lb,kb,ab,core.bound_l Z hw inf (ZF.infinite_insert_l I z hw inf small seed),s,ks,gen⟩

end YesMetaZFC.SetTheory.InnerModel
