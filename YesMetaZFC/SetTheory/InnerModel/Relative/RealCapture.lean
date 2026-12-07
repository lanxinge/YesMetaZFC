import YesMetaZFC.SetTheory.InnerModel.Relative.TruthSyntax
import YesMetaZFC.SetTheory.InnerModel.Relative.RealSeed
import YesMetaZFC.Model.SetTheory.Embedding.ElementaryTrace
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.SetTheory.Card.CountableUnion

/-! # 用实际小壳压低相对构造层号 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal Descriptive
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 只下传相对构造的 Δ₀ 递归证书，种子固定被捕获对象及相对基集。
    因为证书的层号属于传递小壳，其大小由原小壳预算界住。 -/
theorem la_capture_l {ω μ δ S A P : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ)
    (card : M.IsCardinal I δ) (μδ : M.mem μ δ)
    (tr : M.TransitiveSet P) (sp : M.mem S P) (ap : M.mem A P)
    (small : M.CardinalLessOrEqual I P μ) (con : La_d S A) :
    ∃ a X, M.mem a δ ∧ Ja_value_d S a X ∧ M.mem A X := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨w,wit⟩ := (la_witness_l S Z.1 A).mp con
  obtain_dep ⟨D,pair⟩ := KP.exists_pair kp P w
  obtain_dep ⟨ρ,V,rank,dv⟩ := ZF.v_cover_l I Z D
  have vt := v_transitive_l I rank
  have pV := vt D dv P ((pair P).mpr (.inl rfl))
  have wV := vt D dv w ((pair w).mpr (.inr rfl))
  have sV := vt P pV S sp
  obtain_dep ⟨c,R,src,rel⟩ := smdl_membership_l I Z ⟨S,sV⟩
  have model : Smem_d I c V R := ⟨src,rel⟩
  obtain_dep ⟨Y,d,Q,sub,into,ys,el⟩ := selem_hull_bound_l I CM hw inf src (vt P pV) small
  obtain_dep ⟨C,F,j,c',R',ct,iso,jb,read,target,map⟩ := selem_collapse_l Z hw vt model sub el
  have pre x (xp : M.mem x P) : ∃ y, Rd_entry_d y x j := by
    obtain_dep ⟨y,_,xy⟩ := iso.function.2.1 x (into x xp)
    exact ⟨y,(read x y).mpr xy⟩
  obtain_dep ⟨_,fix⟩ := mem_embedding_fixed_l Z ct map.1
    (fun _ _ _ _ a b => map.member_l I Z hw target model a b) tr pre
  let ξ : Env M 2 := ⟨Fin.cases S (fun _ => A),fun _ => S⟩
  let φ := la0_m (.bound 1 : Term 3) .newest (.bound 2)
  have hc : φ.FreeClosed := la0_m_freeClosed _ _ _ rfl rfl rfl
  have move := map.exists_delta_l Z hw ct vt target model φ hc (la0_delta_l ..) ξ ξ
    (Fin.cases (fix S sp) (fun _ => fix A ap))
  have hwit := (la0_sat_l kp (ξ.push w) (.bound 1) .newest (.bound 2)).mpr wit
  obtain_dep ⟨w',wC,hs⟩ := move.mpr ⟨w,wV,hwit⟩
  obtain_dep ⟨a,X,aw,xw,oa,ax,D',G,cert,aD,aX⟩ :=
    (la0_sat_l kp (ξ.push w') (.bound 1) .newest (.bound 2)).mp hs
  have aC := ct w' wC a aw
  obtain_dep ⟨i,ii⟩ := ZF.exists_inclusionInjection Z I (ct a aC)
  obtain_dep ⟨g,gi⟩ := ys
  obtain_dep ⟨h,hi⟩ := ZF.exists_compositionInjection Z I jb.1 gi
  have le := ZF.exists_compositionInjection Z I ii hi
  have lt : M.mem a δ := by
    rcases oa.trichotomy Z.1 card.1 (KP.difference_exists_d kp) (KP.intersection_exists_d kp a δ) with eq | lt | gt
    · exact (ZF.cardinal_not_le_member_l I Z card μδ (Z.1.eq_of_same_members a δ eq ▸ le)).elim
    · exact lt
    · obtain_dep ⟨i,ii⟩ := ZF.exists_inclusionInjection Z I (oa.transitive.memberSubset gt)
      obtain_dep ⟨h,hi⟩ := le
      exact (ZF.cardinal_not_le_member_l I Z card μδ (ZF.exists_compositionInjection Z I ii hi)).elim
  exact ⟨a,X,lt,(rc_value_sat_l Z.1 ..).mpr ⟨w',D',G,cert,aD,aX⟩,ax⟩

/-- 实数基集传递闭包的全部低层节点由自然数、自然数对及其成员界住。 -/
theorem tc_reals_bound_l {ω B S μ : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ)
    (reals : ∀ r, M.mem r B → Fn0_d ω ω r) (small : M.CardinalLessOrEqual I B μ) (tc : Tc_d B S) :
    M.CardinalLessOrEqual I S μ := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨D,prod⟩ := ZF.exists_cartesianProduct Z I ω ω
  have dμ := ZF.infinite_product_l I Z hw inf inf.2 inf.2 prod
  obtain_dep ⟨U,union⟩ := KP.exists_union kp D
  have uμ := ZFC.infinite_union_l I CM hw inf dμ union (fun p pd => by
    obtain_dep ⟨i,_,j,_,a,b,ha,hb,hp⟩ := (prod p).mp pd
    obtain_dep ⟨o,empty⟩ := KP.exists_empty kp
    obtain_dep ⟨s,ins⟩ := KP.exists_insert kp o a
    have sm := ZF.infinite_insert_l I Z hw inf (ZF.exists_inclusionInjection Z I (fun x hx => (empty x hx).elim)) ins
    exact ZF.infinite_insert_l I Z hw inf sm (fun x => (hp x).trans
      (or_congr ⟨fun eq => (ins x).mpr (.inr eq),fun hx => ((ins x).mp hx).elim (fun h => (empty x h).elim) id⟩ Iff.rfl)))
  obtain ⟨V,u₀⟩ := KP.exists_unionOfTwo kp D U
  obtain ⟨W,u₁⟩ := KP.exists_unionOfTwo kp ω V
  obtain ⟨Y,u₂⟩ := KP.exists_unionOfTwo kp B W
  obtain_dep ⟨X,ins⟩ := KP.exists_insert kp Y B
  have xμ := ZF.infinite_insert_l I Z hw inf (ZF.infinite_union_two_l I Z hw inf small
    (ZF.infinite_union_two_l I Z hw inf inf.2 (ZF.infinite_union_two_l I Z hw inf dμ uμ u₀) u₁) u₂) ins
  have sx : M.MemberSubset S X := by
    intro x xs
    have path := (tc_real_reach_l Z hw reals tc x).mp xs
    simp only [tc_real_reach_d] at path
    have intoB x (xb : M.mem x B) := (ins x).mpr (.inl ((u₂ x).mpr (.inl xb)))
    have intoW x (xw : M.mem x W) := (ins x).mpr (.inl ((u₂ x).mpr (.inr xw)))
    have intoV x (xv : M.mem x V) := intoW x ((u₁ x).mpr (.inr xv))
    have pd {r p} (rb : M.mem r B) (pr : M.mem p r) : M.mem p D := (prod p).mpr ((reals r rb).1 p pr)
    rcases path with eq | ⟨r,rb,eq | ⟨p,pr,eq | ⟨q,qp,eq | ⟨y,yq,eq⟩⟩⟩⟩
    · subst x
      exact (ins B).mpr (.inr rfl)
    · subst x
      exact intoB r rb
    · subst x
      exact intoV p ((u₀ p).mpr (.inl (pd rb pr)))
    · subst x
      exact intoV q ((u₀ q).mpr (.inr ((union q).mpr ⟨p,pd rb pr,qp⟩)))
    · subst x
      obtain_dep ⟨i,iw,j,jw,ij⟩ := (reals r rb).1 p pr
      have yw := ((kpair_union_l M ij y).mp ⟨q,qp,yq⟩).elim (fun e => e.symm ▸ iw) (fun e => e.symm ▸ jw)
      exact intoW y ((u₁ y).mpr (.inl yw))
  obtain_dep ⟨i,ii⟩ := ZF.exists_inclusionInjection Z I sx
  obtain_dep ⟨j,jj⟩ := xμ
  exact ZF.exists_compositionInjection Z I ii jj

/-- 任意相对可构造的实数集都已进入高于实数大小的基数层。 -/
theorem la_real_set_capture_l {ω μ δ B S A X : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ)
    (card : M.IsCardinal I δ) (μδ : M.mem μ δ)
    (reals : ∀ r, M.mem r B → Fn0_d ω ω r) (small : M.CardinalLessOrEqual I B μ)
    (tc : Tc_d B S) (sub : M.MemberSubset A B) (con : La_d S A) (lev : Ja_value_d S δ X) :
    M.mem A X := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨T,ins⟩ := KP.exists_insert kp S S
  obtain_dep ⟨P,ins'⟩ := KP.exists_insert kp T A
  have ts : M.MemberSubset S P := fun x hx => (ins' x).mpr (.inl ((ins x).mpr (.inl hx)))
  have tp : M.TransitiveSet P := by
    intro x hx y hy
    rcases (ins' x).mp hx with h | rfl
    · exact ((ins x).mp h).elim (fun h => ts y (tc.1 x h y hy)) (fun e => ts y (e ▸ hy))
    · exact ts y (tc.1 B tc.2.1 y (sub y hy))
  have sp := (ins' S).mpr (.inl ((ins S).mpr (.inr rfl)))
  have ap := (ins' A).mpr (.inr rfl)
  have sb := tc_reals_bound_l CM hw inf reals small tc
  have pb := ZF.infinite_insert_l I Z hw inf (ZF.infinite_insert_l I Z hw inf sb ins) ins'
  obtain_dep ⟨a,Y,aδ,hy,ay⟩ := la_capture_l CM hw inf card μδ tp sp ap pb con
  exact ja_mono_l S (ZF.models_kpi_l Z) (card.1.transitive.memberSubset aδ) hy lev A ay

end YesMetaZFC.SetTheory.InnerModel.Relative
