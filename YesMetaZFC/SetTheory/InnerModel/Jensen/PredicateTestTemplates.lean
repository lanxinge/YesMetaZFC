import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrderDefinition
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemFlag
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSubstitution

/-! # 规范序与一级回答的统一 Σ₁ 读法

把规范序的局部证书和规范见证的固定模板各自收成一条二元公式。
两端使用同一条公式，均无需把全层的规范序作为参数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ pr_order_test_l :
    ∃ φ : Formula 1 2, Pr_sigma1_d φ ∧ φ.FreeClosed ∧
    ∀ ⦃A α X γ O c R⦄, M.IsOrdinal α → Ja_value_d A α X → M.IsOrdinal γ → Ra_order_value_d A γ X O →
      ∀ hs : Spred_d I c X A R, ∀ ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 2,
        Formula.satisfies ρ φ ↔ Rd_entry_d (ρ.bound 0).val (ρ.bound 1).val O := by
  let guard : Formula 1 4 := .conj (.mem (.bound 3) (.bound 1)) (.conj (.mem (.bound 2) (.bound 1))
    (rd_entry0_m (.bound 2) (.bound 3) .newest))
  have hd : guard.IsDelta0 := .conj (.mem ..) (.conj (.mem ..) (rd_entry0_delta_l ..))
  have hc : guard.FreeClosed := ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,by simp -implicitDefEqProofs⟩
  let arg : Fin 2 → Term 4 := Fin.cases (.bound 1) (fun _ => .newest)
  have closed : ∀ i, (arg i).freeSupport = [] := Fin.cases rfl (fun _ => rfl)
  obtain_dep ⟨ψ,pr,cl,read⟩ := pr_s1_guard_l.{u} (.pure hd) (pr_base_closed_l _ hc)
    (pr_order_seg_sigma1_l.bind_l arg)
    ((Definitional.Formula.freeClosed_bind_iff_of_closed arg closed _).mpr pr_order_seg_closed_l)
  refine ⟨.existsE (.existsE ψ),.existsE (.existsE pr),cl,?_⟩
  intro A α X γ O c R oa lev og ord hs ρ
  let N := smdl_structure_l I (R := R) hs.1.2.1
  have sat (T D : N.Domain) : Formula.satisfies ((ρ.push T).push D) ψ ↔
      (∃ u, M.IsOrdinal u ∧ Ra_order_value_d A u T.val D.val) ∧ M.mem (ρ.bound 1).val T.val ∧
      M.mem (ρ.bound 0).val T.val ∧ Rd_entry_d (ρ.bound 0).val (ρ.bound 1).val D.val := by
    rw [read,pr_base_sat_l I k hs (ja_value_trans_l K lev) _ guard hd,
      Formula.satisfies_bind_closed_l ⟨pr_order_seg_m,pr_order_seg_closed_l⟩ _ .newest arg,
      pr_order_seg_read_l Z oa lev hs (fun _ _ => Iff.rfl)]
    simp only [guard,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,rd_entry0_sat_l Z.1]
    exact and_comm
  rw [ja_order_read_l Z oa lev og ord (ρ.bound 1).property]
  exact ⟨fun ⟨T,D,h⟩ => ⟨T.val,T.property,D.val,D.property,(sat T D).mp h⟩,
    fun ⟨T,tx,D,dx,h⟩ => ⟨⟨T,tx⟩,⟨D,dx⟩,(sat ⟨T,tx⟩ ⟨D,dx⟩).mpr h⟩⟩

theoremₛ pr_sw_query_test_l :
    ∃ φ : Formula 1 2, Pr_sigma1_d φ ∧ φ.FreeClosed ∧
    ∀ ⦃A α X γ O c R⦄, M.IsOrdinal α → Ja_value_d A α X → M.IsOrdinal γ → Ra_order_value_d A γ X O →
      ∀ hs : Spred_d I c X A R, ∀ ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 2,
        Formula.satisfies ρ φ ↔ Ra_sw_query_d k A X O (ρ.bound 0).val (ρ.bound 1).val := by
  -- 五个见证为 u,a,i,s 和有序对 ⟨i,s⟩。
  let guard : Formula 1 7 := .conj (kpair0_m .newest (.bound 2) (.bound 1))
    (rd_triple0_m (.bound 5) (.bound 4) (.bound 3) .newest)
  have hd : guard.IsDelta0 := .conj (kpair0_delta_l ..) (rd_triple0_delta_l ..)
  have hc : guard.FreeClosed := by
    refine ⟨kpair0_m_freeClosed _ _ _ rfl rfl rfl,?_⟩
    simp -implicitDefEqProofs [rd_triple0_m]
    exact ⟨kpair0_m_freeClosed _ _ _ rfl rfl rfl,kpair0_m_freeClosed _ _ _ rfl rfl rfl⟩
  let arg : Fin 5 → Term 7 := fun j => .bound ([(6 : Fin 7),4,3,2,1].get j)
  obtain_dep ⟨ψ,pr,cl,read⟩ := pr_s1_guard_l.{u} (.pure hd) (pr_base_closed_l _ hc)
    (pr_skw_sigma1_l.bind_l arg)
    ((Definitional.Formula.freeClosed_bind_iff_of_closed arg (fun _ => rfl) _).mpr pr_skw_closed_l)
  refine ⟨.existsE (.existsE (.existsE (.existsE (.existsE ψ)))),
    .existsE (.existsE (.existsE (.existsE (.existsE pr)))),cl,?_⟩
  intro A α X γ O c R oa lev og ord hs ρ
  let N := smdl_structure_l I (R := R) hs.1.2.1
  have tr := ja_value_trans_l K lev
  have sat (u a i s v : N.Domain) : Formula.satisfies (((((ρ.push u).push a).push i).push s).push v) ψ ↔
      (KPair_d M v.val i.val s.val ∧ Rd_triple_d (ρ.bound 0).val u.val a.val v.val) ∧
      Ra_sw_val_d k A X O u.val a.val i.val s.val (ρ.bound 1).val := by
    rw [read,pr_base_sat_l I k hs tr _ guard hd,Formula.satisfies_bind,
      pr_skw_read_l Z oa lev og ord hs (fun _ _ => Iff.rfl)]
    simp only [guard,Formula.satisfies_conj_iff,kpair0_sat_l Z.1,rd_triple0_sat_l Z.1]
    rfl
  constructor
  · rintro ⟨u,a,i,s,v,ok⟩
    obtain ⟨⟨is',triple⟩,val⟩ := (sat u a i s v).mp ok
    exact ⟨_,u.property,_,a.property,_,i.property,_,s.property,⟨_,is',triple⟩,val⟩
  · rintro ⟨u,ux,a,ax,i,ix,s,sx,⟨v,is',w,av,uw⟩,val⟩
    have vx := (av.mem_l M tr (uw.mem_l M tr (ρ.bound 0).property).2).2
    exact ⟨⟨u,ux⟩,⟨a,ax⟩,⟨i,ix⟩,⟨s,sx⟩,⟨v,vx⟩,
      (sat _ _ _ _ _).mpr ⟨⟨is',w,av,uw⟩,val⟩⟩

end YesMetaZFC.SetTheory.InnerModel
