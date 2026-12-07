import YesMetaZFC.Model.Forcing.Proper.Generic.Elementary
import YesMetaZFC.Model.Forcing.Proper.Syntax
import YesMetaZFC.Model.SetTheory.Embedding.ElementaryTrace
import YesMetaZFC.SetTheory.Ideal.CountableClubTrace

/-! # 在给定传递环境中装配内部泛型初等提升

判定集属于环境 X 时，可在 proper club 中同时闭合统一选择图和地模型司寇伦图。
此装配同时服务累积层环境及实际 H(χ)，不重复主条件与全内部真值的证明。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal SetTheory.InnerModel
universe u
variable {M : SetTheory.Structure.{u}} {B R z : M.Domain}
variable (O : Cond_order_d M B R z) (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP hZF))

/-- 先固定全部内部公式共用的闭包俱乐部。主条件可随后由共同偏序上的论证给出。 -/
theorem ng_elementary_club_l {ω X C b} (hω : M.IsOmega ω) (hb : M.mem b B)
    (hX : M.TransitiveSet X) (hBound : ∀ D, M.MemberSubset D B → M.mem D X)
    (hC : Cc_club_d I ω X C) :
    ∃ C', Cc_club_d I ω X C' ∧ ∀ N, M.mem N C' → M.mem N C ∧
      ∀ q, Mstr_d M B R z N q →
      ∀ U (g : Generic_d M B R z U), U b → U q →
        let E := extension_l M hZF B R z U
        let J := kp_pair_l (ZF.modelsKP (preserves_zf_l O hZF g))
        ∃ Y Z v c T d S : E.Domain,
          (∀ x, E.mem x Y ↔ Ng_mem_d M B R z U X x) ∧
          (∀ x, E.mem x Z ↔ Ng_mem_d M B R z U N x) ∧
          E.IsOmega v ∧ E.TransitiveSet Y ∧ E.CardinalLessOrEqual J Z v ∧
          Smem_d J c Y T ∧ Ssub_d J c d Y T Z S ∧ Selem_d J v c d := by
  let K₀ := ZF.modelsKP hZF
  obtain_dep ⟨u,hu⟩ := KP.exists_empty K₀
  have un := name_empty_l M (KP.exists_pair K₀) B u hu
  have uX := hBound u (fun x hx => (hu x hx).elim)
  obtain_dep ⟨A,hA⟩ := KP.exists_insert K₀ u u
  have AX : M.MemberSubset A X := fun x hx =>
    ((hA x).mp hx).elim (fun h => (hu x h).elim) (fun e => e.symm ▸ uX)
  have uω : M.CardinalLessOrEqual I u ω :=
    ZF.exists_inclusionInjection hZF I (fun x hx => (hu x hx).elim)
  obtain_dep ⟨C₀,c₀,r₀⟩ := Ideal.cc_club_above_l I hZF hω hC AX (ZF.countable_insert_l I hZF hω uω hA)
  obtain ⟨μ,nμ⟩ := ng_name_exists_l M hZF B X
  obtain_dep ⟨w,hw,_,_⟩ := zf_check_l M hZF hb ω
  obtain_dep ⟨D,hD⟩ := scode_exists_l I hZF hω
  obtain_dep ⟨T,hT⟩ := ZF.exists_cartesianProduct hZF I D ω
  obtain_dep ⟨S,hS⟩ := ZF.fseq_space_exists_l I hZF hω X
  obtain_dep ⟨P,hP⟩ := ZF.exists_cartesianProduct hZF I T S
  obtain_dep ⟨K,L,hK,hL,hk,hl⟩ := ng_operations_l hZFC (ssk_mem_s kpair_convention_l)
    (ng_elementary_env_l w μ u) B R z b ω uX hBound hP
  obtain_dep ⟨J,hJ⟩ := ZF.exists_identityBijection hZF I ω
  have tω := ZF.countable_product_l I hZF hω (scode_countable_l I hZF hω hD) ⟨J,hJ.1⟩ hT
  obtain_dep ⟨C₁,c₁,r₁⟩ := ZFC.fc_club_refine_l I hZFC hω hS hP hK tω c₀
  obtain_dep ⟨C₂,c₂,r₂⟩ := ZFC.fc_club_refine_l I hZFC hω hS hP hL tω c₁
  refine ⟨C₂,c₂,fun N hN => ?_⟩
  obtain ⟨n₁,cl⟩ := (r₂ N).mp hN
  obtain ⟨n₀,ck⟩ := (r₁ N).mp n₁
  obtain_dep ⟨nc,seed⟩ := (r₀ N).mp n₀
  have ⟨nX,nω⟩ := hC.members N nc
  refine ⟨nc,fun q hm U g bg qg => ?_⟩
  obtain_dep ⟨Y,Z,v,c,T',d,S',readY,readZ,vω,hc,hs,he⟩ := ng_elementary_l O hZF g bg hω un
    (seed u ((hA u).mpr (.inr rfl))) hw nμ hD hT hS hP hK hL hk hl nX ck cl hm qg
  obtain_dep ⟨Z',v',hz,hv,sz⟩ := ng_countable_l O hZF g hω nω
  have ent := extension_ext_l O hZF g
  have eqZ : Z' = Z := ent.eq_of_same_members _ _ (fun x => (hz x).trans (readZ x).symm)
  have eqv : v' = v := ent.eq_of_same_members _ _ (fun x => ⟨hv.2 v vω.1 x,vω.2 v' hv.1 x⟩)
  exact_pack ⟨Y,Z,v,c,T',d,S',readY,readZ,vω,ng_transitive_l O hZF g hX readY,eqZ ▸ eqv ▸ sz,hc,hs,he⟩

/-- 自动构造内部初等 N、主加强，以及每个泛型中的可数初等 N[G]；不交付未实现的闭包参数。 -/
theorem ng_elementary_on_l {ω A p X} (hω : M.IsOmega ω) (hP : Proper_d I ω B R z)
    (hA : M.CardinalLessOrEqual I A ω) (hp : M.mem p B) (hpz : p ≠ z)
    (hX : M.TransitiveSet X) (hBound : ∀ D, M.MemberSubset D B → M.mem D X)
    (hAX : M.MemberSubset A X) :
    ∃ c T N d S q, Smem_d I c X T ∧ Ssub_d I c d X T N S ∧
      Selem_d I ω c d ∧ M.MemberSubset A N ∧ M.CardinalLessOrEqual I N ω ∧
      Below_d M B R z q p ∧ Mstr_d M B R z N q ∧
      ∀ U (hU : Generic_d M B R z U), U q →
        let E := extension_l M hZF B R z U
        let J := kpair_interpretation_l E (extension_ext_l O hZF hU) (internal_pair_l O hZF hU)
        ∃ Y Z v c' T' d' S' : E.Domain,
          (∀ x, x ∈ Y ↔ Ng_mem_d M B R z U X x) ∧ (∀ x, x ∈ Z ↔ Ng_mem_d M B R z U N x) ∧
          E.IsOmega v ∧ E.TransitiveSet Y ∧ E.CardinalLessOrEqual J Z v ∧ Smem_d J c' Y T' ∧
          Ssub_d J c' d' Y T' Z S' ∧ Selem_d J v c' d' := by
  obtain_dep ⟨A', hA'⟩ := KP.exists_insert (ZF.modelsKP hZF) A p
  have ha := ZF.countable_insert_l I hZF hω hA hA'
  have hpX := hX B (hBound B (fun _ h => h)) p hp
  have hA'X : M.MemberSubset A' X := fun x hx =>
    ((hA' x).mp hx).elim (hAX x) (fun he => he.symm ▸ hpX)
  obtain_dep ⟨c,T₀,hModel,hMem⟩ := smdl_membership_l I hZF ⟨p,hpX⟩
  obtain_dep ⟨C₀, hC₀, hMaster⟩ := hP X (hX B (hBound B (fun _ h => h)))
  obtain_dep ⟨C,hC,lift⟩ := ng_elementary_club_l O hZFC hω hp hX hBound hC₀
  obtain_dep ⟨N,d,S₀,hSub,hElem,hAN,hN⟩ := selem_club_hull_l I hZFC hω hModel hC hA'X ha
  have hN₀ := (lift N hN).1
  have hCount := (hC₀.members N hN₀).2
  obtain_dep ⟨q,hqp,hm⟩ := hMaster N hN₀ p (hAN p ((hA' p).mpr (.inr rfl))) hp hpz
  refine_pack ⟨c, T₀, N, d, S₀, q, ⟨hModel, hMem⟩, hSub, hElem,
    fun a ha => hAN a ((hA' a).mpr (.inl ha)), hCount, hqp, hm, ?_⟩
  intro U hU hq
  exact (lift N hN).2 q hm U hU (hU.upward q p hq hp hqp.2.2) hq

end YesMetaZFC.Model.Forcing.Internal
