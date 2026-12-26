import YesMetaZFC.SetTheory.Stationary.ComparisonWitness
import YesMetaZFC.Model.Forcing.Ground.BackgroundExtension
open scoped YesMetaZFC.Tactic.Slim

/-! # 从实际壳内见证读回背景的比较真值 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {c X R : M.Domain} (src : Smem_d I c X R) (tr : M.TransitiveSet X)
local_alias "H₀" => smdl_structure_l I (R := R) src.1.2.1

include tr in
theoremₛ mq_claim_truth_l (native : (H₀).Models ZFC) (w a Q T : (H₀).Domain)
    (hw : M.IsOmega w.val) (O : Cond_order_d (H₀) Q T Q) {H x s}
    (coded : Gset_d Q.val T.val Q.val X H) (fx : Fn0_d w.val w.val x)
    (claim : Mq_claim_d s X Q.val T.val w.val a.val H x) :
    if s then Mq_query_d Z w.val a.val x else ¬ Mq_query_d Z w.val a.val x := by
  let z := ZFC.models_zf_l native
  let G : (H₀).Domain → Prop := fun p => M.mem p.val H
  let L := extension_l (H₀) z Q T Q G
  have g := ((src.generic_code_l I Z.1 tr (ZF.modelsKP z) Q T Q H).mp coded).2
  let zl := preserves_zf_l O z g
  let k := ZF.modelsKP zl
  have ni : Function.Injective (Subtype.val : (H₀).Domain → M.Domain) := fun _ _ e => Subtype.ext e
  have nf := smem_full_l I src tr
  have wn : (H₀).IsOmega w := by
    obtain ⟨u,hu⟩ := ZF.exists_omega z
    have eq := (image_omega_kp_l Subtype.val ni nf z (ZF.modelsKP Z) hu).eq_l Z.1 hw
    exact ni eq ▸ hu
  obtain ⟨τ,ht,b,hb,p,hp,r,hr,base,test,rows⟩ := claim
  let t : (H₀).Domain := ⟨τ,ht⟩
  let pos (u : M.Domain) (h : M.mem u H) : (H₀).Domain :=
    ⟨u,tr Q.val Q.property u (coded.proper u h).1⟩
  let b₀ := pos b hb
  obtain ⟨v,cv,typed⟩ := (nr_base_read_l I src tr z.1 Q T w b₀ t (pos p hp)).mp base
  have force := (qs_check_read_l I src tr z.1 (mq_root_closed_l s) Q T t w a b₀ t (pos r hr)).mp test
  obtain ⟨j,check,jf,ji⟩ := check_map_l O z g (b := b₀) hb
  have ground u := (gval_check_map_l O z g hb j check u (j u)).mpr rfl
  obtain ⟨y,ty⟩ := name_value_l (R := T) (z := Q) (U := G) typed.2.2.1
  have fy := fn0_of_function_l k (fn_name_val_l O z g typed (b := pos p hp) hp
    (check w v cv) (check w v cv) ty)
  obtain ⟨_,l,_,_,li,lf,lg,_⟩ := bg_extension_l Z src tr z O coded
  have lw := lg _ _ (ground w)
  have la := lg _ _ (ground a)
  have ly : l y = x := by
    have lf₀ := (fe_fn_image_l zl.1 Z.1 l li lf _ _ _).mp fy
    rw [lw] at lf₀
    apply lf₀.ext_l Z.1 fx
    intro i hi
    obtain ⟨u,hu,iu⟩ := fx.2.1 i hi
    obtain ⟨d,hd,edge⟩ := rows i hi u hu iu
    let i₀ : (H₀).Domain := ⟨i,tr _ w.property _ hi⟩
    let u₀ : (H₀).Domain := ⟨u,tr _ w.property _ hu⟩
    have h := (nr_edge_read_l I src tr z.1 Q T b₀ t i₀ u₀ (pos d hd)).mp edge
    have entry := (nentry_truth_l z O g (b := b₀) hb ty j check i₀ u₀).mp ⟨pos d hd,hd,h⟩
    have moved := (image_entry_iff_l l li lf (KP.exists_pair k) Z.1 _ _ _).mp entry
    rw [lg _ _ (ground i₀),lg _ _ (ground u₀)] at moved
    exact ⟨u,moved,iu⟩
  have wl := image_omega_kp_l j ji jf z k wn
  have dc := ZFC.dc_l (kp_pair_l k) (preserves_zfc_l O native g) wl
  have move := mq_query_image_l zl Z l li lf (a := j a) (z := y) wl (lw.symm ▸ hw) dc
  rw [lw,la,ly] at move
  have sat := (qs_truth_l z O g (mq_root_closed_l s) (ω := w) (a := a) (b := b₀)
    hb j ground ty ty).mp ⟨pos r hr,hr,force⟩
  have truth := (mq_root_sat_l zl s _).mp sat
  cases s
  · exact fun h => truth (move.mpr h)
  · exact move.mp truth

include Z in
theoremₛ Mq_claim_d.image_l {N : Structure.{v}} (e : M.Domain → N.Domain)
    (ei : Function.Injective e) (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (kn : N.Models KP) {s Q T w a H x} (claim : Mq_claim_d s X Q T w a H x) :
    Mq_claim_d s (e X) (e Q) (e T) (e w) (e a) (e H) (e x) := by
  obtain ⟨τ,ht,b,hb,p,hp,r,hr,base,test,rows⟩ := claim
  have mem {x y} := @image_member_l M N e ei ef x y
  refine ⟨e τ,mem.mpr ht,e b,mem.mpr hb,e p,mem.mpr hp,e r,mem.mpr hr,?_,?_,?_⟩
  · transferₛ from base via e using [nr_base_delta_l] reading nr_base_sat_l
  · transferₛ from test via e using [qs_check_delta_l,mq_root_closed_l s] reading qs_check_sat_l
  · intro i hi y hy iy
    obtain ⟨i,iw,rfl⟩ := (ef _ _).mp hi
    obtain ⟨y,yw,rfl⟩ := (ef _ _).mp hy
    obtain ⟨d,hd,edge⟩ := rows i iw y yw
      ((image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Z)) kn.1 _ _ _).mpr iy)
    refine ⟨e d,mem.mpr hd,?_⟩
    transferₛ from edge via e using [nr_edge_delta_l] reading nr_edge_sat_l

end YesMetaZFC.SetTheory.Stationary
