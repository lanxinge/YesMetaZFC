import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.Model.Forcing.Proper.Elementary.Membership

/-! # 同步坍塌中的实际积字母表 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private theorem mh_product_model_l {c X R : M.Domain} (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (kp : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    {n} (ρ : Env (smdl_structure_l I (R := R) src.1.2.1) n) (P U V : Term n) :
    Formula.satisfies ρ (Formula.isCartesianProduct kpair_convention_l P U V) ↔
      M.IsCartesianProduct I (P.eval ρ).val (U.eval ρ).val (V.eval ρ).val := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let p := P.eval ρ
  let a := U.eval ρ
  let b := V.eval ρ
  have mem (x y : L.Domain) := smem_member_l I src.1 src.2 x y
  have code (x y z : L.Domain) := Model.Forcing.Internal.smem_kpair_l I src.1 src.2 tr x y z
  rw [Formula.satisfies_isCartesianProduct_iff (kp_pair_l kp)]
  constructor
  · intro h x
    constructor
    · intro hx
      let y : L.Domain := ⟨x,tr p.val p.property x hx⟩
      obtain_dep ⟨u,hu,v,hv,uv⟩ := (h y).mp ((mem y p).mpr hx)
      exact ⟨u.val,(mem u a).mp hu,v.val,(mem v b).mp hv,(code y u v).mp uv⟩
    · rintro ⟨u,hu,v,hv,xuv⟩
      let s : L.Domain := ⟨u,tr a.val a.property u hu⟩
      let t : L.Domain := ⟨v,tr b.val b.property v hv⟩
      obtain_dep ⟨y,yst⟩ := (kp_pair_l kp).total s t
      have eq := (I).unique ((code y s t).mp yst) xuv
      exact eq ▸ (mem y p).mp ((h y).mpr ⟨s,(mem s a).mpr hu,t,(mem t b).mpr hv,yst⟩)
  · intro h x
    constructor
    · intro hx
      obtain_dep ⟨u,hu,v,hv,uv⟩ := (h x.val).mp ((mem x p).mp hx)
      let s : L.Domain := ⟨u,tr a.val a.property u hu⟩
      let t : L.Domain := ⟨v,tr b.val b.property v hv⟩
      exact ⟨s,(mem s a).mpr hu,t,(mem t b).mpr hv,(code x s t).mpr uv⟩
    · rintro ⟨u,hu,v,hv,uv⟩
      exact (mem x p).mpr ((h x.val).mpr ⟨u.val,(mem u a).mp hu,v.val,(mem v b).mp hv,(code x u v).mp uv⟩)

/-- 实际逆坍塌的三个坐标一同运输。两侧的内部配对见证由各自的 KP 给出。 -/
theorem mh_product_collapse_l {ω X c R Y d S j P A B P' A' B' : M.Domain}
    (hw : M.IsOmega ω) (src : Smem_d I c X R) (dst : Smem_d I d Y S)
    (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y) (map : Smap_d I ω c d X Y j)
    (kpX : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (kpY : (smdl_structure_l I (R := S) dst.1.2.1).Models KP)
    (p : Rd_entry_d P P' j) (a : Rd_entry_d A A' j) (b : Rd_entry_d B B' j) :
    M.IsCartesianProduct I P A B ↔ M.IsCartesianProduct I P' A' B' := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let N := smdl_structure_l I (R := S) dst.1.2.1
  let ρ : Env L 3 := ⟨fun i => [⟨P,map.1.1.input_mem_of_pairMember p⟩,⟨A,map.1.1.input_mem_of_pairMember a⟩,
    ⟨B,map.1.1.input_mem_of_pairMember b⟩].get i,fun _ => ⟨P,map.1.1.input_mem_of_pairMember p⟩⟩
  let σ : Env N 3 := ⟨fun i => [⟨P',map.1.1.output_mem_of_pairMember p⟩,⟨A',map.1.1.output_mem_of_pairMember a⟩,
    ⟨B',map.1.1.output_mem_of_pairMember b⟩].get i,fun _ => ⟨P',map.1.1.output_mem_of_pairMember p⟩⟩
  let φ := Formula.isCartesianProduct kpair_convention_l (.bound (0 : Fin 3)) (.bound 1) (.bound 2)
  exact (mh_product_model_l Z src trX kpX ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((smap_source_l I Z hw src.1 dst.1 map φ (Formula.isCartesianProduct_freeClosed _ _ _ _ rfl rfl rfl) ρ σ
      (Fin.cases p (Fin.cases a (Fin.cases b (fun i => Fin.elim0 i))))).trans
        (mh_product_model_l Z dst trY kpY σ (.bound 0) (.bound 1) (.bound 2)))

end YesMetaZFC.SetTheory.Pmax
