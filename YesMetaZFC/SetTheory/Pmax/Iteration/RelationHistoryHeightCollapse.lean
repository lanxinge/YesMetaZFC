import YesMetaZFC.SetTheory.Pmax.Condition.SeedGeneric
import YesMetaZFC.Model.Forcing.Ground.BackgroundExtension
import YesMetaZFC.Model.Forcing.Ground.Ordinals
import YesMetaZFC.Model.Forcing.Collapse.NameCode

/-! # 可数传递地模型的实际辅助坍缩与序数高度 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在背景中实际选择有限序列坍缩的泛型，并将原名字商呈示为同一背景中的传递集合。
    检查值逐点固定，扩张满射取值于原集合，扩张序数恰是地模型序数。 -/
theorem il_height_collapse_l {ω D c R : M.Domain}
    (hw : M.IsOmega ω) (dc : Dc_d I ω) (tr : M.TransitiveSet D) (src : Smem_d I c D R)
    (native : (smdl_structure_l I (R := R) src.1.2.1).Models ZFC)
    (small : M.CardinalLessOrEqual I D ω)
    (w X : (smdl_structure_l I (R := R) src.1.2.1).Domain)
    (nw : (smdl_structure_l I (R := R) src.1.2.1).IsOmega w)
    (inh : ∃ x, (smdl_structure_l I (R := R) src.1.2.1).mem x X) :
    let N := smdl_structure_l I (R := R) src.1.2.1
    let W := ZFC.models_zf_l native
    ∃ (B T : N.Domain) (G Y : M.Domain), Cond_order_d N B T B ∧
      Gset_d B.val T.val B.val D G ∧
      let U := fun p : N.Domain => M.mem p.val G
      let E := extension_l N W B T B U
      ∃ (V : E.Models ZFC) (e : E.Domain → M.Domain) (j : N.Domain → E.Domain) (f : E.Domain),
        M.TransitiveSet Y ∧ Function.Injective e ∧
        (∀ y, M.mem y Y ↔ ∃ x, e x = y) ∧
        (∀ x y, M.mem y (e x) ↔ ∃ t, E.mem t x ∧ e t = y) ∧
        (∀ x, e (j x) = x.val) ∧ Function.Injective j ∧
        (∀ x y, E.mem y (j x) ↔ ∃ t, N.mem t x ∧ j t = y) ∧ E.IsOmega (j w) ∧
        E.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f (j w) (j X) ∧
        E.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f (j w) (j X) ∧
        ∀ y, M.IsOrdinal y → (M.mem y Y ↔ M.mem y D) := by
  let N := smdl_structure_l I (R := R) src.1.2.1
  let W := ZFC.models_zf_l native
  let J := kp_pair_l (ZF.modelsKP W)
  let a : N.Domain → M.Domain := Subtype.val
  have ai : Function.Injective a := fun _ _ h => Subtype.ext h
  have af := smem_full_l I src tr
  have am {x y : N.Domain} := image_member_l a ai af (a := x) (b := y)
  obtain_dep ⟨B,T,space,ord,order⟩ := fseq_collapse_order_l W nw X
  obtain_dep ⟨p,empty,pw⟩ := nw.1.1
  have pp : Fn0_d p X p := ⟨fun t ht => (empty t ht).elim,fun t ht => (empty t ht).elim,
    fun t ht => (empty t ht).elim⟩
  have pB := (space p).mpr ⟨p,pw,fn0_function_l (ZF.modelsKP W) pp⟩
  have O := image_cond_order_l (ZF.modelsKP W) Z.1 a ai af ord
  obtain_dep ⟨G,_,gg,g⟩ := co_seed_generic_l Z hw dc tr src (ZF.modelsKP W) small B.property T.property O (am.mpr pB)
  let U := fun p : N.Domain => M.mem p.val G
  let E := extension_l N W B T B U
  let V : E.Models ZFC := preserves_zfc_l ord native g
  let Z' := ZFC.models_zf_l V
  let K' := ZF.modelsKP Z'
  obtain_dep ⟨Y,e,trY,ran,ei,ef,fixed,onto⟩ := bg_extension_l Z src tr W ord gg
  obtain_dep ⟨b,hb⟩ := g.inhabited
  obtain_dep ⟨j,jv,jf,ji,jord⟩ := check_map_ordinals_l ord W g hb
  have fix x : e (j x) = x.val := fixed x (j x) ((gval_check_map_l ord W g hb j jv x (j x)).mpr rfl)
  have wo : E.IsOmega (j w) := image_omega_l (hEN := Z'.1) j ji jf W
    (fun _ => KP.mem_minimal_exists_d K') nw (fun t => KP.difference_exists_d K' t (j w))
  obtain_dep ⟨f,ff,sur,_⟩ := fseq_generic_surjection_l W nw space order g ord inh hb j ji jf jv
  refine_pack ⟨B,T,G,Y,ord,gg,V,e,j,f,trY,ei,fun y => ⟨onto y,fun ⟨x,eq⟩ => eq ▸ ran x⟩,ef,fix,ji,jf,wo,ff,sur,?_⟩
  intro y oy
  constructor
  · intro hy
    obtain ⟨x,rfl⟩ := onto y hy
    obtain ⟨a,_,rfl⟩ := (jord x).mp (image_ordinal_reflect_l e ei ef Z.1 oy)
    exact fix a ▸ a.property
  · intro hy
    have eq : e (j ⟨y,hy⟩) = y := fix ⟨y,hy⟩
    exact eq ▸ ran (j ⟨y,hy⟩)

end YesMetaZFC.SetTheory.Pmax
