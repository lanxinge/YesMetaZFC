import YesMetaZFC.Model.SetTheory.Embedding.Relative
import YesMetaZFC.Model.SetTheory.Internal.WellFoundedSyntax

/-! # 良基背景中初等图限制到实际传递子模型 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 同一个大行初等图将整个实际子根初等地送往其像。限制图读取原边，
    用背景良基性将每个内部程序还原后，应用两侧的同一相对化公式。 -/
theorem Smap_d.transitive_restrict_l {ω b B R u U S π X Y c d R₀ S₀ : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (bt : M.TransitiveSet B) (ut : M.TransitiveSet U)
    (pa : Smem_d I b B R) (pb : Smem_d I u U S) (map : Smap_d I ω b u B U π)
    (xy : Rd_entry_d X Y π) (xt : M.TransitiveSet X) (yt : M.TransitiveSet Y)
    (src : Smem_d I c X R₀) (dst : Smem_d I d Y S₀) :
    ∃ j, Smap_d I ω c d X Y j ∧ ∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ Rd_entry_d x y π := by
  obtain_dep ⟨f,left,fread⟩ := rr_layer_mem_l I Z pa bt (map.1.1.input_mem_of_pairMember xy) xt
  obtain_dep ⟨g,right,gread⟩ := rr_layer_mem_l I Z pb ut (map.1.1.output_mem_of_pairMember xy) yt
  obtain_dep ⟨j,fn,jread⟩ := map.layer_map_l Z hw pa.1 pb.1 left right xy
  have graph x y : Rd_entry_d x y j ↔ M.mem x X ∧ Rd_entry_d x y π := by
    rw [jread]
    refine and_congr_right fun hx => ⟨?_,?_⟩
    · rintro ⟨a,b,xa,ab,yb⟩
      obtain rfl := ((fread x a).mp xa).2
      obtain rfl := ((gread y b).mp yb).2
      exact ab
    · intro edge
      have hy := (map.member_l I Z hw pa pb edge xy).mp hx
      exact ⟨x,y,(fread x x).mpr ⟨hx,rfl⟩,edge,(gread y y).mpr ⟨hy,rfl⟩⟩
  obtain_dep ⟨id,idmap,idread⟩ := smap_identity_l I Z (c := b) hw
  obtain_dep ⟨C,codes⟩ := scode_exists_l I Z hw
  obtain_dep ⟨E,space⟩ := ZF.exists_functionSpace Z I ω X
  obtain_dep ⟨D,space'⟩ := ZF.exists_functionSpace Z I ω Y
  let nx : Nonempty {x // M.mem x X} := src.1.2.1.elim fun x hx => ⟨⟨x,hx⟩⟩
  let ny : Nonempty {y // M.mem y Y} := dst.1.2.1.elim fun y hy => ⟨⟨y,hy⟩⟩
  refine ⟨j,⟨fn,C,codes,fun a h k ha hh hk assign => ?_⟩,graph⟩
  obtain_dep ⟨n,F,r,code,program,hr⟩ := (codes a).mp ha
  have form : Sformula_d I ω a n F r := ⟨code,program,hr⟩
  rw [satisfies_decode_l I Z.1 src.1 form space, satisfies_decode_l I Z.1 dst.1 form space']
  obtain_dep ⟨m,v,φ,_,vw,closed,decode⟩ := sfm_decompile_l Z wf hw program hr
  have vals i : ∃ x : {x // M.mem x X}, Rd_entry_d (v i) x.val h := by
    obtain_dep ⟨x,hx,edge⟩ := hh.2.2 (v i) (vw i)
    exact ⟨⟨x,hx⟩,edge⟩
  obtain_dep ⟨x,hx⟩ := Classical.axiomOfChoice vals
  have images i : ∃ y : {y // M.mem y Y}, Rd_entry_d (x i).val y.val j := by
    obtain_dep ⟨y,hy,edge⟩ := fn.1.2.2 (x i).val (x i).property
    exact ⟨⟨y,hy⟩,edge⟩
  obtain_dep ⟨y,hy⟩ := Classical.axiomOfChoice images
  obtain ⟨x₀,hx₀⟩ := src.1.2.1
  obtain ⟨y₀,hy₀⟩ := dst.1.2.1
  let α : Env (rt_model_l X nx) m := ⟨x,fun _ => ⟨x₀,hx₀⟩⟩
  let β : Env (rt_model_l Y ny) m := ⟨y,fun _ => ⟨y₀,hy₀⟩⟩
  have mid := smap_peer_l Z hw pa.1 pa.1 pb.1 idmap map left right
    ((idread X X).mpr ⟨left.member,rfl⟩) xy nx ny φ closed α β
    (fun i => (x i).val) (fun i => (x i).val) (fun i => (y i).val)
    (fun i => (idread _ _).mpr ⟨bt X left.member _ (x i).property,rfl⟩)
    (fun i => ((graph _ _).mp (hy i)).2)
    (fun i => (fread _ _).mpr ⟨(x i).property,rfl⟩)
    (fun i => (gread _ _).mpr ⟨(y i).property,rfl⟩)
  exact (decode X R₀ E c h src.1 (rf_ext_mem_l I Z.1 xt src) space ((space h).mpr hh) ⟨α.bound,α.free⟩ hx).trans
    ((smem_formula_l I src nx φ α).symm.trans (mid.trans ((smem_formula_l I dst ny φ β).trans
      (decode Y S₀ D d k dst.1 (rf_ext_mem_l I Z.1 yt dst) space' ((space' k).mpr hk) ⟨β.bound,β.free⟩
        (fun i => assign (v i) (vw i) _ _ (hx i) (hy i))).symm)))

end YesMetaZFC.SetTheory.Internal
