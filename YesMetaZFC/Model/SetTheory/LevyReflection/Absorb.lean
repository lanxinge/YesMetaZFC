import YesMetaZFC.SetTheory.FinitarySmall
import YesMetaZFC.Model.SetTheory.LevyReflection.SmallImage

/-! # 与小集合逐点相交的反射壳

μ 不可数正则。从小种子开始，反复把上一步出现的每个小集合的全部成员
加入下一步，再对同一组 Skolem 函数闭合。内部 ω 步的并仍小于 μ。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} {ω μ A X T F D R : M.Domain}

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Fc_absorb_step_d / fc_absorb_step_m (ω μ X A T F R Y) in M using I :=
  ⟪Y ⊆ X ∧ A ⊆ Y ∧ Fc_below_d(ω,μ,Y) ∧ Fc_closed_d(ω,T,F,Y) ∧
    ∀ x, Fc_seen_d(R,x) → x ∈ Y ∧ (Fc_below_d(ω,μ,x) → x ⊆ Y)⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
variable (hw : M.IsOmega ω) (wm : M.mem ω μ) (reg : M.IsRegularCardinal I μ)
  (tr : M.TransitiveSet X) (ax : M.MemberSubset A X) (small : Fc_below_d I ω μ A)
  (fn : M.IsSetFunctionFromTo I F D X) (tm : M.CardinalLessOrEqual I T ω)
include C hw wm reg tr ax small fn tm

private theoremₛ fc_absorb_step_l {i} (im : M.mem i μ) (seq : M.IsSequenceOfLength I R i)
    (rows : ∀ ⦃j B⦄, M.PairMember I j B R → M.MemberSubset B X ∧ Fc_below_d I ω μ B) :
    ∃ Y, Fc_absorb_step_d I ω μ X A T F R Y := by
  obtain_dep ⟨_,U,_,_,ux,um,seen⟩ := ZFC.fc_small_prefix_l I C hw wm reg im seq rows
  obtainₛ B,cut := ⟪x ∈ U | Fc_below_d(ω,μ,x)⟫ using I
  obtainₛ V,un := ⟪⋃ B⟫
  have bu : M.MemberSubset B U := fun x h => ((cut x).mp h).1
  have vm := ZFC.fc_small_union_l I C hw wm reg (um.subset_l I Z bu) un
    (fun x xb => ((cut x).mp xb).2)
  have vx : M.MemberSubset V X := by
    intro y yv
    obtain_dep ⟨x,xb,yx⟩ := (un y).mp yv
    exact tr x (ux x (bu x xb)) y yx
  obtainₛ H,add := ⟪A ∪ U⟫
  obtainₛ E,put := ⟪H ∪ V⟫
  have om := reg.isCardinal.1
  have em := (small.union_l I Z hw om wm um add).union_l I Z hw om wm vm put
  have ex : M.MemberSubset E X := fun x h => ((put x).mp h).elim
    (fun xh => ((add x).mp xh).elim (ax x) (ux x)) (vx x)
  obtain_dep ⟨Y,ey,yx,ym,closed⟩ := ZFC.fc_small_hull_l I C hw fn tm ex em
  have hy : M.MemberSubset H Y := fun y yh => ey y ((put y).mpr (.inl yh))
  refine ⟨Y,yx,fun x xa => hy x ((add x).mpr (.inl xa)),ym,closed,?_⟩
  intro x hx
  have xu := (seen x).mpr hx
  exact ⟨hy x ((add x).mpr (.inr xu)),fun sm y yx =>
    ey y ((put y).mpr (.inr ((un y).mpr ⟨x,(cut x).mpr ⟨xu,sm⟩,yx⟩)))⟩

/-- 并壳内的每个小集合都逐点属于并壳。 -/
theoremₛ ZFC.fc_absorb_l :
    ∃ H, M.MemberSubset A H ∧ M.MemberSubset H X ∧ Fc_below_d I ω μ H ∧ Fc_closed_d I ω T F H ∧
      ∀ x, M.mem x H → Fc_below_d I ω μ x → M.MemberSubset x H := by
  let φ : BinarySchema 6 := ⟨closedₛ fc_absorb_step_m (𝒞 := 𝒞)
    (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 6 := ⟨fun i => [F,T,A,X,μ,ω].get i,fun _ => X⟩
  have sat s Y : φ.denote ρ s Y ↔ Fc_absorb_step_d I ω μ X A T F s Y :=
    readₛ fc_absorb_step_sat_l I Z.1 ..
  have read {i R} (seq : M.IsRecursiveSequence I (φ.denote ρ) R i) {j Y} (jy : M.PairMember I j Y R) :
      ∃ S, M.IsRestrictionOf I S R j ∧ Fc_absorb_step_d I ω μ X A T F S Y := by
    obtain_dep ⟨S,sr,step⟩ := seq.2 j ((seq.1.2.2 j).mpr ⟨Y,jy⟩) Y jy
    exact ⟨S,sr,(sat S Y).mp step⟩
  have rows {i R} (seq : M.IsRecursiveSequence I (φ.denote ρ) R i) {j B} (jb : M.PairMember I j B R) :
      M.MemberSubset B X ∧ Fc_below_d I ω μ B :=
    (read seq jb).elim fun _ h => ⟨h.2.1,h.2.2.2.1⟩
  have ow := hw.isOrdinal (ZF.modelsKP Z)
  obtain_dep ⟨R,rs⟩ := ZFC.transfinite_dependent_choice_l I C hw ow φ ρ (by
    intro i R iw seq
    exact (fc_absorb_step_l I C hw wm reg tr ax small fn tm (reg.isCardinal.1.transitive ω wm i iw)
      seq.1 (fun _ _ h => rows seq h)).imp fun Y h => (sat R Y).mpr h)
  obtain_dep ⟨L,H,ran,un,hx,hm,seen⟩ :=
    ZFC.fc_small_prefix_l I C hw wm reg wm rs.1 (fun _ _ h => rows rs h)
  have prior {i j B Y} (ij : M.mem i j) (ib : M.PairMember I i B R) (jy : M.PairMember I j Y R)
      x (xb : M.mem x B) : M.mem x Y ∧ (Fc_below_d I ω μ x → M.MemberSubset x Y) := by
    obtain_dep ⟨S,sr,h⟩ := read rs jy
    exact h.2.2.2.2 x ⟨i,B,(sr.2 i B).mpr ⟨ij,ib⟩,xb⟩
  obtain_dep ⟨o,_,ow'⟩ := hw.1.1
  obtain_dep ⟨B,ob⟩ := (rs.1.2.2 o).mp ow'
  obtain_dep ⟨_,_,first⟩ := read rs ob
  refine ⟨H,fun x xa => (seen x).mpr ⟨o,B,ob,first.2.1 x xa⟩,hx,hm,?_,?_⟩
  · refine ZF.fc_chain_closed_l I Z hw ow ⟨o,ow'⟩ rs.1 ran un
      (fun _ _ _ _ ij ib jy x xb => (prior ij ib jy x xb).1) ?_
    intro i Y iy
    exact (read rs iy).elim fun _ h => h.2.2.2.2.1
  · intro x xh sm y yx
    obtain_dep ⟨i,B,ib,xb⟩ := (seen x).mp xh
    obtain_dep ⟨j,ij,jw⟩ := hw.1.2 i ((rs.1.2.2 i).mpr ⟨B,ib⟩)
    obtain_dep ⟨Y,jy⟩ := (rs.1.2.2 j).mp jw
    exact (seen y).mpr ⟨j,Y,jy,(prior ij.predecessor_mem ib jy x xb).2 sm y yx⟩

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 固定一张内部 Skolem 图，供链上所有阶段同时使用。 -/
theoremₛ ZFC.lr_skolem_l {d V S} (hw : M.IsOmega ω) (dst : Smem_d I d V S) :
    ∃ T D F, M.CardinalLessOrEqual I T ω ∧ M.IsSetFunctionFromTo I F D V ∧
      ∀ Y, M.MemberSubset Y V → Fc_closed_d I ω T F Y →
        ∃ b Q, Ssub_d I d b V S Y Q ∧ Selem_d I ω d b := by
  obtain_dep ⟨_,_,_,T,D,F,h⟩ := ssk_exists_l I C hw d dst.1.2.1
  obtainₛ _f,self := ⟪idₛ(ω)⟫ using I
  have small := ZF.countable_product_l I Z hw (scode_countable_l I Z hw h.codes) ⟨_,self.1⟩ h.labels
  exact ⟨T,D,F,small,h.graph,fun Y yv cl => selem_of_skolem_l I Z hw dst.1 h.codes yv
    (h.point_mem_l I Z hw dst.1 cl) (h.closed_l I yv cl)⟩

/-- 给第二条链一个小种子，返回能逐点读取所有小成员的实际反射图。 -/
theoremₛ ZFC.lr_absorb_l (hw) (wm : M.mem ω μ) (reg : M.IsRegularCardinal I μ)
    (Φ : List Lr_formula) (small : Fc_below_d I ω μ A) (sub : M.MemberSubset ω A) (wa : M.mem ω A) :
    ∃ B j, Lr_map_d k ω B j Φ ∧ Fc_below_d I ω μ B ∧
      (∀ y, M.mem y A → ∃ x, Rd_entry_d x y j) ∧
      ∀ {a b}, Rd_entry_d a b j → Fc_below_d I ω μ b → ∀ y, M.mem y b → ∃ x, Rd_entry_d x y j := by
  obtain_dep ⟨δ,V,rank,lim,wd,hh,av,refl⟩ := ZFC.lr_hereditary_l C hw Φ A
  have tv := v_transitive_l I rank
  obtain_dep ⟨d,S,dst⟩ := smdl_membership_l I Z ⟨A,av⟩
  obtain_dep ⟨T,D,F,sm,fn,elem⟩ := ZFC.lr_skolem_l C hw dst
  obtain_dep ⟨Y,ay,yv,⟨ν,vm,inf,_,inj⟩,cl,all⟩ :=
    ZFC.fc_absorb_l I C hw wm reg tv (tv A av) small fn sm
  obtain_dep ⟨b,Q,sy,he⟩ := elem Y yv cl
  obtain_dep ⟨B,j,map,bij,_⟩ :=
    ZFC.lr_map_of_hull_l C hw lim wd hh tv dst sy he refl (fun x hx => ay x (sub x hx)) (ay ω wa)
  have hit y hy := (bij.2 y hy).imp fun _ h => h.2
  exact ⟨B,j,map,⟨ν,vm,inf,ZF.exists_compositionInjection Z I bij.1 inj⟩,fun y hy => hit y (ay y hy),
    fun ab low y hy => hit y (all _ (bij.1.1.output_mem_of_pairMember ab) low y hy)⟩

end YesMetaZFC.SetTheory
