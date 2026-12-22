import YesMetaZFC.Model.SetTheory.Embedding.ElementaryTrace
import YesMetaZFC.SetTheory.Collapse.EmbeddingFixed
import YesMetaZFC.SetTheory.Card.FiniteParameters

/-! # 带固定传递参数的可数有界真值副本 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l ZC
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l ZC)
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))

/-- 在给定传递载体内部取可数初等壳，再坍塌。固定参数和全部闭的 Δ₀ 真值保持，
    返回原载体的实际成员嵌入可用来给副本赋秩。 -/
theoremₛ sc_countable_params_l {ω A U} {n} (hw : M.IsOmega ω)
    (trU : M.TransitiveSet U) (neU : ∃ x, M.mem x U) (trA : M.TransitiveSet A)
    (sizeA : M.CardinalLessOrEqual I A ω) (aU : M.MemberSubset A U)
    (v : Fin n → M.Domain) (vU : ∀ i, M.mem (v i) U) :
    ∃ (B j : M.Domain) (w : Fin n → M.Domain), M.TransitiveSet B ∧ M.CardinalLessOrEqual I B ω ∧
      M.MemberSubset A B ∧ (∀ i, M.mem (w i) B) ∧ (∀ i, M.mem (v i) A → w i = v i) ∧
      M.IsSetInjectionFromTo I j B U ∧
      (∀ x y a b, Rd_entry_d x a j → Rd_entry_d y b j → (M.mem x y ↔ M.mem a b)) ∧
      (∀ a, M.mem a A → Rd_entry_d a a j) ∧ (∀ i, Rd_entry_d (w i) (v i) j) ∧
      ∀ φ : Formula 1 n, φ.FreeClosed → φ.IsDelta0 →
        (Formula.satisfies ⟨w,fun _ => ω⟩ φ ↔ Formula.satisfies ⟨v,fun _ => ω⟩ φ) := by
  obtain_dep ⟨F,hF,cols⟩ := ZF.finite_params_l I Z hw v
  obtainₛ C, join := ⟪A ∪ F⟫
  haveₛ sizeC := ZF.countable_union_two_l via [Z, ZF.finite_countable_l I Z hw hF]
  have cU x (hx : M.mem x C) : M.mem x U := ((join x).mp hx).elim (aU x) (fun h => by
    obtainₛ i from (cols x).mp h
    exact hi ▸ vU i)
  obtain_dep ⟨c,R,model,reln⟩ := smdl_membership_l I Z neU
  let mem : Smem_d I c U R := ⟨model,reln⟩
  obtain_dep ⟨X,d,S,B,K,j,e,T,_,cx,_,_,trB,iso,sizeB,read,src,map⟩ :=
    selem_hull_collapse_l ZC hw trU mem cU sizeC
  have cover x (xA : M.mem x A) : ∃ y, Rd_entry_d y x j := by
    chaseₛ [iso.function, (cx x ((join x).mpr (.inl xA)))] at x as ⟨y,_,xy⟩
    exact ⟨y,(read x y).mpr xy⟩
  have has i : ∃ y, M.mem y B ∧ Rd_entry_d y (v i) j := by
    have h := cx (v i) ((join (v i)).mpr (.inr ((cols (v i)).mpr ⟨i,rfl⟩)))
    chaseₛ [iso, iso.function]
  obtain_dep ⟨w,entry⟩ := Classical.axiomOfChoice has
  have edge x y a b (xa : Rd_entry_d x a j) (yb : Rd_entry_d y b j) := map.member_l I Z hw src mem xa yb
  obtain_dep ⟨sub,fix⟩ := mem_embedding_fixed_l Z trB map.1 edge trA cover
  refine_pack ⟨B,j,w,trB,sizeB,sub,fun i => (entry i).1,fun i h => ?_,map.1,edge,fix,fun i => (entry i).2,?_⟩
  · balance [map.1.2]
  · intro φ closed delta
    transferₛ via map

end YesMetaZFC.SetTheory.Internal
