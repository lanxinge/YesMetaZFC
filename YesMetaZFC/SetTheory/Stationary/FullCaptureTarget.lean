import YesMetaZFC.SetTheory.Stationary.BadShell
import YesMetaZFC.Model.SetTheory.Reflection.FinitaryHull

/-! # 传递目标内的有界捕获壳

把旧像、捕获条件和它的精确交迹加入种子。在目标内部取同一 Skolem 图的
最小壳。任意背景闭壳仍包含该最小壳，因此取壳保留捕获交迹。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)
variable {N : M.Domain} (tr : M.TransitiveSet N) (nn : Nonempty {x // M.mem x N})
local notation "𝒩" => rt_model_l (M := M) N nn
variable (C : (rt_model_l N nn).Models ZFC)
local notation "Zₙ" => ZFC.models_zf_l C
local notation "J" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

include tr in
theorem ft_target_capture_l {X : M.Domain} {w U μ A E b t : (𝒩).Domain}
    (hw : M.IsOmega w.val) (inf : (𝒩).IsInfiniteCardinal J w μ)
    (au : (𝒩).MemberSubset A U) (ax : M.MemberSubset A.val X)
    (sa : (𝒩).CardinalLessOrEqual J A μ)
    (bu : (𝒩).mem b U) (be : (𝒩).mem b E) (bx : M.mem b.val X)
    (tu : (𝒩).MemberSubset t U) (tb : (𝒩).mem t b)
    (hit : Ch_hit_d b.val X t.val) (st : (𝒩).CardinalLessOrEqual J t μ)
    {e R u C₀ Q T D F : (𝒩).Domain} (model : Smem_d J e U R)
    (skolem : Ssk_d J w e U u C₀ Q T D F)
    (closed : Fc_closed_d I w.val T.val F.val X) :
    ∃ Y : (𝒩).Domain, Bh_elem_d J w U Y ∧ (𝒩).CardinalLessOrEqual J Y μ ∧
      (𝒩).MemberSubset A Y ∧ M.MemberSubset Y.val X ∧ Ch_capture_d E Y := by
  let K : (𝒩).Models KP := ZF.modelsKP Zₙ
  have wn := rt_omega_l tr nn Z.1 w hw
  obtain ⟨o,_,ow⟩ := wn.1.1
  obtain ⟨i,infw⟩ := inf.2
  obtain ⟨n,nμ,_⟩ := infw.1.2.2 o ow
  obtain ⟨B,one⟩ := KP.exists_singleton K b
  obtain ⟨f,ff,_⟩ := ZF.exists_constantFunction Zₙ J (source := B) nμ
  have sb : (𝒩).CardinalLessOrEqual J B μ := ⟨f,ff,fun x y _ hx hy =>
    ((one x).mp (ff.input_mem_of_pairMember hx)).trans ((one y).mp (ff.input_mem_of_pairMember hy)).symm⟩
  obtain ⟨L,lb⟩ := KP.exists_unionOfTwo K B t
  obtain ⟨P,pa⟩ := KP.exists_unionOfTwo K A L
  have sml : (𝒩).CardinalLessOrEqual J P μ :=
    ZF.infinite_union_two_l J Zₙ wn inf sa (ZF.infinite_union_two_l J Zₙ wn inf sb st lb) pa
  have inU : (𝒩).MemberSubset P U := fun x hx => ((pa x).mp hx).elim (au x)
    (fun h => ((lb x).mp h).elim (fun hx => ((one x).mp hx).symm ▸ bu) (tu x))
  have inX : M.MemberSubset P.val X := by
    intro x hx
    let y : (𝒩).Domain := ⟨x,tr P.val P.property x hx⟩
    rcases (pa y).mp hx with hy | hy
    · exact ax x hy
    · rcases (lb y).mp hy with hb | ht
      · have eq : x = b.val := congrArg Subtype.val ((one y).mp hb)
        exact eq.symm ▸ bx
      · exact hit.1 x ht
  obtain ⟨Y,hull,minimal⟩ := rt_fc_hull_l Z tr nn Zₙ w U T D F P hw skolem.graph inU
  obtain ⟨j,jw⟩ := ZF.exists_identityBijection Zₙ J w
  obtain ⟨g,gt⟩ := ZF.countable_product_l J Zₙ wn (scode_countable_l J Zₙ wn skolem.codes) ⟨j,jw.1⟩ skolem.labels
  have tm := ZF.exists_compositionInjection Zₙ J gt infw
  have size := mh_finitary_bound_l J C wn inf skolem.params skolem.domain skolem.graph tm sml hull
  have point := skolem.point_mem_l J Zₙ wn model.1 hull.2.2.1
  obtain ⟨v,S,sub,elem⟩ := selem_of_skolem_l J Zₙ wn model.1 skolem.codes hull.2.1 point
    (skolem.closed_l J hull.2.1 hull.2.2.1)
  have yx := minimal X inX closed
  have ty : (𝒩).MemberSubset t Y := fun x hx => hull.1 x ((pa x).mpr (.inr ((lb x).mpr (.inr hx))))
  have by' := hull.1 b ((pa b).mpr (.inr ((lb b).mpr (.inl ((one b).mpr rfl)))))
  have hitY : Ch_hit_d b.val Y.val t.val := ⟨(rt_member_subset_l tr nn t Y).mp ty,hit.2.1,
    fun z hz x hx xy => hit.2.2 z hz x hx (yx x xy)⟩
  let ρ : Env (𝒩) 3 := ⟨Fin.cases t (Fin.cases Y (fun _ => b)),fun _ => b⟩
  have inside := (ch_hit_sat_l ρ (.bound 2) (.bound 1) .newest).mp
    ((rt_model_delta_l tr nn (ch_hit_delta_l (.bound 2) (.bound 1) .newest) ρ).mpr
      ((ch_hit_sat_l ..).mpr hitY))
  exact ⟨Y,⟨e,R,v,S,model,sub,elem⟩,size,fun x hx => hull.1 x ((pa x).mpr (.inl hx)),yx,
    b,be,by',t,tb,inside⟩

end YesMetaZFC.SetTheory.Stationary
