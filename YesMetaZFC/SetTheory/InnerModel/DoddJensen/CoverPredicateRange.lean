import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverEmbedding
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreIterates
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemHullImage

/-! # 从低支撑生成性取得 K 中的覆盖

只需覆盖 j[u]，再添单个端点 j(u) 和一个参数像。闭壳在 K 中构造，
大小在背景中估计，故不要求 K 与背景对基数计算一致。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {ω R X Y T L a b u s p μ η j g : M.Domain}

section
variable (Z : M.Models ZF) (hw : M.IsOmega ω)
local_alias "k" => ZF.modelsKP Z
include hw

/-- 在内类中重作给定层的规范壳，向上读回后得到背景中的最小壳。 -/
theoremₛ Im_d.skolem_l {N : Structure.{v}} {e : N.Domain → M.Domain} (W : N.Models ZF)
    (im : Im_d (M := M) (N := N) e) {r y t : N.Domain}
    (sub : M.MemberSubset (e t) (e y)) (ob : M.IsOrdinal b) (ord : Ra_order_value_d (e r) b (e y) L) :
    ∃ H, Ra_sw_hull_d k ω (e r) (e y) L (e t) (e H) := by
  let l := ZF.modelsKP W
  obtainₛ w,wo := ⟪ωₛ[N]⟫ via W
  obtain rfl := KP.kp_omega_image_eq_l l k e im.inj im.full wo hw
  obtain_dep ⟨d,rfl⟩ := im.ord b ob
  have od := (KP.kp_ord_image_l l k e im.inj im.full (a := d)).mpr ob
  obtain_dep ⟨U,P,inner⟩ := ra_order_value_exists_l (ZF.models_kpi_l W) r d
  obtain ⟨uy,rfl⟩ := ra_order_value_unique_l (ZF.models_kpi_l Z) (inner.image_l e im.inj im.full) ord
  obtain rfl := im.inj uy
  obtain_dep ⟨H,hull⟩ := ra_sw_hull_order_l W wo od inner
    (show N.MemberSubset t U from fun x h => im.mem_l.mp (sub _ (im.mem_l.mpr h)))
  exact ⟨H,hull.transitive_image_l W Z e im.inj im.full wo hw od inner⟩

local_alias "D" => dj_core_model_l Z ω
local_alias "l" => ZF.modelsKP (dj_core_zf_l Z hw)

/-- 在 K 中添一个常数，保留背景中的插入刻画。 -/
theoremₛ Dj_core_d.adjoin_l (ct : Dj_core_d k ω T) (cp : Dj_core_d k ω p) :
    ∃ U, Dj_core_d k ω U ∧ ∀ x, M.mem x U ↔ M.mem x T ∨ x = p := by
  let t : D.Domain := ⟨T,ct⟩
  let q : D.Domain := ⟨p,cp⟩
  obtainₛ U,add := ⟪t ∪ {q}⟫ via l
  exact ⟨U.val,U.property,(dj_core_inner_l Z ω).insert_l add⟩

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 式 (6.1)。源模型由 u+1 与 p 生成，则覆盖 j[u] 的代价也足以覆盖 j[η]。 -/
theoremₛ Dj_hit_d.generated_l (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ)
    (oe : M.IsOrdinal η) (ue : M.mem u η) (us : M.SuccessorOf s u)
    (cr : Dj_core_d k ω R) (oa : M.IsOrdinal a) (lx : Ja_value_d R a X)
    (gen : Ra_generated_d k ω R X s p) (ly : Ra_level_d R Y) (emb : Spred_s1_emb_d I X R Y R g)
    (agree : ∀ i, M.mem i η → ∀ y, Rd_entry_d i y j ↔ Rd_entry_d i y g)
    (hit : Dj_hit_d k ω μ j u) : Dj_hit_d k ω μ j η := by
  obtain_dep ⟨b,ob,lev⟩ := ly
  obtain_dep ⟨c,E,d,F,sx,sy,f⟩ := emb
  obtain_dep ⟨A,α,P,V,cut,oα,ord,seed,hull⟩ := gen
  have eq := ra_cut_unique_l Z.1 cut (show Ra_cut_d R X R from
    ⟨fun x h => ⟨sx.2.1 x h,h⟩,fun _ _ h => h⟩)
  subst A
  have src x (hx : M.mem x V) := hull.2.1.1 x (hull.1 x hx)
  obtain_dep ⟨v,vy,uv⟩ := f.inject.1.2.2 u (src u ((seed u).mpr (.inl us.predecessor_mem)))
  obtain_dep ⟨q,qy,pq⟩ := f.inject.1.2.2 p (src p ((seed p).mpr (.inr rfl)))
  have cy := cr.jensen_l Z hw ob lev
  obtain_dep ⟨B,cb,⟨w,small⟩,cover⟩ := hit
  -- 保留落在目标层里的点，只把端点与参数像作为单个元素加入。
  obtainₛ A,cut := ⟪x ∈ B | x ∈ Y⟫
  have ca := cy.cut_l Z hw cb (ra_cut_iff_l.mpr cut)
  obtain_dep ⟨D,cd,add⟩ := ca.adjoin_l Z hw (cy.transitive_l Z vy)
  obtain_dep ⟨T,ct,put⟩ := cd.adjoin_l Z hw (cy.transitive_l Z qy)
  have sub : M.MemberSubset T Y := by
    intro x xt
    rcases (put x).mp xt with xd | rfl
    · exact ((add x).mp xd).elim (fun xa => ((cut x).mp xa).2) (fun e => e.symm ▸ vy)
    · exact qy
  obtainₛ _,inc := ⟪A ↪ B⟫ using I via (show M.MemberSubset A B from fun x hx => ((cut x).mp hx).1)
  have size := ZF.infinite_insert_l I Z hw inf
    (ZF.infinite_insert_l I Z hw inf (ZF.exists_compositionInjection Z I inc small) add) put
  obtain_dep ⟨β,Q,oβ,ord'⟩ := ja_order_rep_l Z ob lev
  obtain_dep ⟨B',out⟩ := (dj_core_inner_l Z ω).skolem_l Z hw (dj_core_zf_l Z hw)
    (r := ⟨R,cr⟩) (y := ⟨Y,cy⟩) (t := ⟨T,ct⟩) sub oβ ord'
  let H := B'.val
  have gen' : Ra_sw_hull_d k ω R Y Q T H := out
  obtain_dep ⟨_,_,_,_,fn,_,_,_,_,_,_,closed⟩ := gen'.chain_l Z hw oβ ord'
  refine ⟨H,B'.property,ZFC.fc_hull_bound_l I C hw inf fn inf.2 size closed,?_⟩
  -- H 的原像对规范选择闭合，且包含源种子，因而等于 X。
  obtainₛ W,sep := ⟪x ∈ X | ∃ y ∈ H, rd_entry0_sat_l(x,y,g)⟫
  have pre x : M.mem x W ↔ ∃ y, M.mem y H ∧ Rd_entry_d x y g :=
    (sep x).trans ⟨And.right,fun h => h.elim fun y hy =>
      ⟨f.inject.1.input_mem_of_pairMember hy.2,y,hy⟩⟩
  have cl := gen'.2.1.preimage_l Z hw oa lx ob lev oα ord oβ ord' sx sy f pre
  have vw : M.MemberSubset V W := by
    intro x xv
    apply (pre x).mpr
    rcases (seed x).mp xv with xs | rfl
    · rcases (us x).mp xs with xu | eq
      · obtain_dep ⟨y,hy,xy⟩ := f.inject.1.2.2 x (src x xv)
        have yb := cover x xu y ((agree x (oe.transitive u ue x xu) y).mpr xy)
        have ya := (cut y).mpr ⟨yb,hy⟩
        have yd := (add y).mpr (.inl ya)
        exact ⟨y,gen'.1 y ((put y).mpr (.inl yd)),xy⟩
      · obtain rfl := Z.1.eq_of_same_members x u eq
        exact ⟨v,gen'.1 v ((put v).mpr (.inl ((add v).mpr (.inr rfl)))),uv⟩
    · exact ⟨q,gen'.1 q ((put q).mpr (.inr rfl)),pq⟩
  intro i ie y iy
  have ig := (agree i ie y).mp iy
  obtain_dep ⟨z,zh,iz⟩ := (pre i).mp (hull.2.2 W vw cl i (f.inject.1.input_mem_of_pairMember ig))
  exact f.inject.1.1.2 i z y iz ig ▸ zh

end YesMetaZFC.SetTheory.InnerModel
