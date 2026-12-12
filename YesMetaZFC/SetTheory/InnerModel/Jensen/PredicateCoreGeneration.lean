import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstCore
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemHullImage

/-! # 第一核由坍塌后的种子生成

逆坍塌固定整段低序数，并把参数原像送到原参数。源层由这批种子生成的壳，
其像恰是原来的最小壳。逆坍塌在原壳上满射，故源层自身等于它的壳。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
/-- 一段序数和一个参数生成整个带谓词载体，不附加任何临界点限制。 -/
set_predicate Ra_generated_d / ra_generated_m (ω U X ρ p) in M using k, k.1 :=
  ⟪∃ A β L T, Ra_cut_d(U,X,A) ∧ KP.ord0_sat_l(β) ∧ Ra_order_value_d(A,β,X,L) ∧
    (∀ x, x ∈ T ↔ x ∈ ρ ∨ Formula.satisfies_extensionalEq_iff_eq(x,p)) ∧ Ra_sw_hull_d(ω,A,X,L,T,X)⟫

theorem Ra_c1_d.generated_l (Z : M.Models ZF) {ω A α c C R ρ p H B D j b : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (h : Ra_c1_d (ZF.modelsKP Z) ω A α C ρ p H B D j b) :
    let k := ZF.modelsKP Z
    ∃ u d S β L T, ∃ sy : Spred_d (kp_pair_l k) d B D S,
      Spred_s1map_d (kp_pair_l k) d S c R j sy.1 sx.1 ∧ Rd_entry_d u p j ∧
      (∀ x, M.mem x T ↔ M.mem x ρ ∨ x = u) ∧ M.IsOrdinal β ∧
      Ra_order_value_d D β B L ∧ Ra_sw_hull_d k ω D B L T B := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨T',γ,L',seed,og,ord,hull⟩ := h.hull
  obtain_dep ⟨d,S,c',R',sy,sx',f⟩ := h.embedding
  obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 sx sx'
  have pH := hull.1 p ((seed p).mpr (.inr rfl))
  obtain_dep ⟨u,uB,up⟩ := h.range.2 p pH
  obtain ⟨ob,hB,_⟩ := h.level
  have low : M.MemberSubset ρ B := fun x hx => h.range.1.1.input_mem_of_pairMember (h.fixed x hx)
  obtain_dep ⟨T,β,L,F,seed',oβ,ord',sub⟩ := ra_sw_projectum_hull_l Z ob hw hB low uB
  have seeds y : M.mem y T' ↔ ∃ x, M.mem x T ∧ Rd_entry_d x y j := by
    refine (seed y).trans ⟨?_,?_⟩
    · rintro (low | rfl)
      · exact ⟨y,(seed' y).mpr (.inl low),h.fixed y low⟩
      · exact ⟨u,(seed' u).mpr (.inr rfl),up⟩
    · rintro ⟨x,xT,xy⟩
      rcases (seed' x).mp xT with low | eu
      · exact .inl (f.inject.1.1.2 x x y (h.fixed x low) xy ▸ low)
      · subst x
        exact .inr (f.inject.1.1.2 u p y up xy).symm
  obtain_dep ⟨F',out,range⟩ := sub.image_l Z hw ob hB oa hC oβ ord' og ord sy sx f seeds
  obtain rfl := out.unique_l k hull
  have eq : F = B := by
    refine Z.1.eq_of_same_members F B fun x => ⟨sub.2.1.1 x,?_⟩
    intro xb
    obtain_dep ⟨y,yH,xy⟩ := h.range.1.1.2.2 x xb
    obtain_dep ⟨z,zF,zy⟩ := (range y).mp yH
    exact f.inject.2 z x y zy xy ▸ zF
  exact ⟨u,d,S,β,L,T,sy,f,up,seed',oβ,ord',eq ▸ sub⟩

end YesMetaZFC.SetTheory.InnerModel
