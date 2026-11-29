import YesMetaZFC.SetTheory.Pmax.Iteration.RelationArchiveWindow
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationBadTailPair

/-! # 原坏尾史换到实际遗传根 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l ZC
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在同一阶段序上把实际坏史换到给定根。唯一改变的模型行是根行，
    临界元素、理想及窗口值使用同一根同构，末行的原下降函数保持。 -/
theorem il_bad_window_reroot_l {ω α z κ J i a c X R d Y S π κ' J' a' : M.Domain}
    (hw : M.IsOmega ω) (src : Smdl_d I c X R) (dst : Smdl_d I d Y S)
    (bj : M.IsSetBijectionFromTo I π X Y) (map : Smap_d I ω c d X Y π)
    (κπ : Rd_entry_d κ κ' π) (Jπ : Rd_entry_d J J' π) (aπ : Rd_entry_d a a' π)
    (kp : (smdl_structure_l I (R := S) dst.2.1).Models KP)
    (th : Sc_theory_d I ω Y S) (un : Sc_uniform_d I ω Y S κ')
    (later : i ≠ z) (bad : Il_bad_window_d Z ω α z κ J i a c) :
    Il_bad_window_d Z ω α z κ' J' i a' d := by
  obtain ⟨T,Q,G,H,b,B,U,j,v,f,diag,linear,zα,empty,root,steps,limits,end',leg,last,model,av,down⟩ := bad
  obtain ⟨E,N,r,rows,zr,pack,fixed⟩ := il_history_reroot_rows_l ZC hw diag zα root src dst bj map
  obtain ⟨K,arrows⟩ := il_history_recode_arrows_l ZC hw diag rows
  obtain ⟨ι,back,read⟩ := il_recode_inverse_l Z hw src dst bj map
  have kp₀ := back.native_models_l Z hw dst src kp
  have th₀ := th.map_l I Z hw dst src back
  have ext : Rf_ext_d I Y S := fun a ha b hb same => congrArg Subtype.val
    (kp.1.eq_of_same_members ⟨a,ha⟩ ⟨b,hb⟩ (fun t => same t.val t.property))
  have un₀ := il_uniform_image_l Z hw dst src ext (back.extensional_l Z hw dst src ext) back ((read κ' κ).mpr κπ) un
  obtain ⟨H',root',steps',_⟩ := il_recode_successors_l ZC hw diag rows arrows root src dst zr pack
    (bj.1.1.input_mem_of_pairMember κπ) (bj.1.1.input_mem_of_pairMember Jπ) κπ Jπ kp₀ th₀ un₀ steps
  have new := il_recode_diagram_l Z hw diag rows arrows
  have limits' := il_recode_limits_l Z diag rows arrows limits
  obtain ⟨c₀,X₀,R₀,p,b',B',U',σ,row⟩ := rows.node_l Z diag end'.predecessor_mem
  have base := (fixed i p b' σ row.archive row.code later).1
  have eb := diag.model_function.2 i b' b base last
  subst b'
  obtain ⟨eB,eU⟩ := smdl_unique_l I row.new_model model
  subst B' U'
  have old := diag.elementary z i j c X R b B U leg root last src model
  have vB := old.1.1.output_mem_of_pairMember av
  have vv := (fixed i p b σ row.archive row.code later).2 B U model v vB
  obtain ⟨j',leg'⟩ := arrows.image_edge_l Z diag.map_domain leg
  have a'v := (arrows.read z i j r p d b π σ j' leg zr row.archive pack row.code leg').2 a' v |>.mpr
    ⟨a,v,aπ,av,vv⟩
  exact ⟨T,N,K,H',b,B,U,j',v,f,new,linear,zα,empty,root',steps',limits',end',leg',row.new_entry,model,a'v,down⟩

/-- 旧小尾史使用大行坍塌的标记集合为真实新根。三个原参数都由同一比较方块读值，
    这里可直接采用规范种子的成员码及其闭性。 -/
theorem il_bad_tail_collapsed_root_l
    {ω α Q G Q' G' A F k c X R b Y S m f d N U p H e T β z i κ J ζ κ₁ J₁ ζ₁ κ' J' ζ' : M.Domain}
    (hw : M.IsOmega ω) (pair : Il_pair_rows_d I α Q G Q' G' A F)
    (km : Rd_entry_d k m A) (kf : Rd_entry_d k f F) (kc : Rd_entry_d k c Q) (kb : Rd_entry_d k b Q')
    (src : Smdl_d I c X R) (large : Smdl_d I b Y S) (dst : Smem_d I d N U) (trN : M.TransitiveSet N)
    (collapse : Smap_d I ω b d Y N p) (onto : M.IsSetBijectionFromTo I p Y N)
    (mh : Rd_entry_d m H p) (root : Smem_d I e H T)
    (κf : Rd_entry_d κ κ₁ f) (Jf : Rd_entry_d J J₁ f) (ζf : Rd_entry_d ζ ζ₁ f)
    (κp : Rd_entry_d κ₁ κ' p) (Jp : Rd_entry_d J₁ J' p) (ζp : Rd_entry_d ζ₁ ζ' p)
    (kp : (smdl_structure_l I (R := T) root.1.2.1).Models KP)
    (th : Sc_theory_d I ω H T) (un : Sc_uniform_d I ω H T κ')
    (later : i ≠ z) (bad : Il_bad_window_d Z ω β z κ J i ζ c) :
    Il_bad_window_d Z ω β z κ' J' i ζ' e := by
  obtain ⟨π,bj,map,read⟩ := pair.collapsed_cut_l Z hw km kf kc kb src large dst trN collapse onto mh root
  exact il_bad_window_reroot_l ZC hw src root.1 bj map ((read κ κ').mpr ⟨κ₁,κf,κp⟩)
    ((read J J').mpr ⟨J₁,Jf,Jp⟩) ((read ζ ζ').mpr ⟨ζ₁,ζf,ζp⟩) kp th un later bad

end YesMetaZFC.SetTheory.Pmax
