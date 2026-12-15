import YesMetaZFC.SetTheory.LargeCardinal.Absorption.HeightPreserve
import YesMetaZFC.Model.Forcing.Order.SubsetSyntax
import YesMetaZFC.Model.Forcing.Collapse.Synchronized

/-! # 同一次吸收的积泛型与原大坍缩商 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

section
variable (Z₀ : M.Models ZF)

private set_predicate Ag_collapse_src_d / ag_collapse_m (w k l Q T P U) in M using Z₀.1, (kp_pair_l (ZF.modelsKP Z₀)) :=
  ⟪(∃ a, a ∈ k) ∧ Formula.satisfies_cardinalLessOrEqual_iff(k,l) ∧ Formula.satisfies_isInfiniteCardinal_iff(w,l) ∧
    fseq_space_sat_l(w,k,Q) ∧ fseq_space_sat_l(w,l,P) ∧ co_subset_sat_l(Q,T) ∧ co_subset_sat_l(P,U)⟫

end

/-- 在同一吸收枝上从积滤子生成大坍缩的实际滤子。
    单一坍缩商的背景传递呈示固定所有地面对象，指定名字仍取值为原实数。 -/
theoremₛ Ag_real_d.collapse_l {Ω c X R z Q G b f H x : M.Domain} (hw : M.IsOmega Ω)
    (source : Smem_d I c X R)
    (native : (smdl_structure_l I (R := R) source.1.2.1).Models ZF)
    {ω κ δ A : (smdl_structure_l I (R := R) source.1.2.1).Domain}
    {p : Ag_forcing_d native ω κ δ A} (s : Ag_system_d native p)
    {r : Ag_branch_d Z Ω z c X Q G b (fun i => (s.aux_params_l native i).val) f}
    (hκ : ∃ a, (smdl_structure_l I (R := R) source.1.2.1).mem a κ)
    (small : (smdl_structure_l I (R := R) source.1.2.1).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP native)) κ δ)
    (inf : (smdl_structure_l I (R := R) source.1.2.1).IsInfiniteCardinal (kp_pair_l (ZF.modelsKP native)) ω δ)
    (real : Ag_real_d Z r H x) (rel : M.IsSetRelation I x) :
    let N := smdl_structure_l I (R := r.W) r.target.1.2.1
    ∃ H', M.MemberSubset H' (r.w 3).val ∧
      Generic_d N (r.w 3) (r.w 4) (r.w 3) (fun q => M.mem q.val H') ∧
        let E := extension_l N r.native (r.w 3) (r.w 4) (r.w 3) (fun q => M.mem q.val H')
        E.Models ZF ∧ ∃ Y, ∃ e : E.Domain → M.Domain,
          M.TransitiveSet Y ∧ M.MemberSubset r.N Y ∧ (∀ a, M.mem (e a) Y) ∧ Function.Injective e ∧
          (∀ a y, M.mem y (e a) ↔ ∃ t, E.mem t a ∧ e t = y) ∧
          (∀ a t, Gval_d N (r.w 3) (r.w 4) (r.w 3) (fun q => M.mem q.val H') a t → e t = a.val) ∧
          ∃ y, e y = x := by
  let P := smdl_structure_l I (R := R) source.1.2.1
  let N := smdl_structure_l I (R := r.W) r.target.1.2.1
  obtain_dep ⟨e₀,_,read⟩ := r.map.project_l I Z hw source.1 r.target.1
  have src : Ag_collapse_src_d native ω κ δ p.Q p.T p.P p.U :=
    ⟨hκ,small,inf,p.small_space,p.big_space,p.small_edges,p.big_edges⟩
  have dst : Ag_collapse_src_d r.native (r.w 0) (e₀ κ) (e₀ δ) (r.w 1) (r.w 2) (r.w 3) (r.w 4) := by
    transferₛ from src via r.map using [hw, source.1, r.target.1,
      r.images 0, read κ, read δ, r.images 1, r.images 2, r.images 3, r.images 4]
  obtain_dep ⟨nw,nsub,ninf,ps,qs,rp,rq⟩ := dst
  obtain_dep ⟨prod,O,_,_,_⟩ := r.product_data_l Z hw source native s
  obtain_dep ⟨L,_⟩ := r.dense_data_l Z hw source native s
  obtain_dep ⟨K,F,coded,accepted,_,Y,e,tY,sub,range,ei,ef,base,⟨u,ux⟩,_⟩ := real.background_l Z hw source native s rel
  let U := Ag_prod_d Z r H K
  have injN : Function.Injective (Subtype.val : N.Domain → M.Domain) := fun _ _ eq => Subtype.ext eq
  have fullN := smem_full_l I r.target r.transitive
  have memN {a b} := image_member_l (M := N) (N := M) Subtype.val injN fullN (a := a) (b := b)
  have cg := ((r.target.generic_code_l I Z.1 r.transitive (ZF.modelsKP r.native) (r.w 5) (r.w 6) (r.w 5) F).mp coded).2
  have eqU : (fun q : N.Domain => M.mem q.val F) = U := funext fun q => propext (accepted q)
  have gU : Generic_d N (r.w 5) (r.w 6) (r.w 5) U := eqU ▸ cg
  obtain_dep ⟨D,dense,g,iso⟩ := fseq_product_extension_l r.native r.frame.omega nw ninf nsub ps qs rp rq prod O L gU
  -- 在背景按同一张实际稠密图取滤子的逆像。
  let W := (r.w 3).val
  letₛ H' := ⟪q ∈ W | ∃ t ∈ F, entry_sat_l(q, t, ⌜D.val⌝ₛ)⟫ with pull
  have member q : M.mem q.val H' ↔ Pull_generic_d N D U q := by
    have entry (p t : N.Domain) := image_entry_iff_l Subtype.val injN fullN (KP.exists_pair (ZF.modelsKP r.native)) Z.1 p t D
    constructor
    · intro hq
      obtain_dep ⟨_,t,ht,ed⟩ := (pull q.val).mp hq
      obtain_dep ⟨u,_,rfl⟩ := (fullN (r.w 5) t).mp ((coded.proper t ht).1)
      exact ⟨u,(entry q u).mpr ed,(accepted u).mp ht⟩
    · rintro ⟨t,ed,ht⟩
      have hq := (dense.domain q t ed).1.1
      exact (pull q.val).mpr ⟨memN.mpr hq,t.val,(accepted t).mpr ht,(entry q t).mp ed⟩
  have same : (fun q : N.Domain => M.mem q.val H') = Pull_generic_d N D U := funext fun q => propext (member q)
  have transfer (V : N.Domain → Prop) (gen : Generic_d N (r.w 3) (r.w 4) (r.w 3) V)
      (iso : Miso_over_d (extension_l N r.native (r.w 3) (r.w 4) (r.w 3) V)
        (extension_l N r.native (r.w 5) (r.w 6) (r.w 5) U) (Gval_d N (r.w 3) (r.w 4) (r.w 3) V)
        (Gval_d N (r.w 5) (r.w 6) (r.w 5) U)) :
      let E := extension_l N r.native (r.w 3) (r.w 4) (r.w 3) V
      E.Models ZF ∧ ∃ Y, ∃ j : E.Domain → M.Domain,
        M.TransitiveSet Y ∧ M.MemberSubset r.N Y ∧ (∀ a, M.mem (j a) Y) ∧ Function.Injective j ∧
        (∀ a y, M.mem y (j a) ↔ ∃ t, E.mem t a ∧ j t = y) ∧
        (∀ a t, Gval_d N (r.w 3) (r.w 4) (r.w 3) V a t → j t = a.val) ∧ ∃ y, j y = x := by
    obtain_dep ⟨j,jm,ji,js,jg⟩ := iso
    obtain_dep ⟨v,eq⟩ := js u
    refine_pack ⟨by balance [preserves_zf_l] ,Y,e ∘ j,tY,sub,fun a => range (j a),ei.comp ji,?_,
      fun a t ht => base a (j t) ((jg a t).mp ht),v,(congrArg e eq).trans ux⟩
    intro a y
    apply (ef (j a) y).trans
    refine ⟨?_,fun ⟨t,ht,ty⟩ => ⟨j t,(jm t a).mp ht,ty⟩⟩
    rintro ⟨t,ht,ty⟩
    obtain_dep ⟨v,rfl⟩ := js t
    exact ⟨v,(jm v a).mpr ht,ty⟩
  exact ⟨H',fun q hq => ((pull q).mp hq).1,same.symm ▸ g,transfer _ (same.symm ▸ g) (same.symm ▸ iso)⟩

end YesMetaZFC.SetTheory.LargeCardinal
