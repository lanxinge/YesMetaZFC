import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreWindowModel

/-! # 壳中的函数和初段上的相对构造

保留 τ 和鼠模型基的原像，就可以在同一范围里回拉旧函数，并容纳另选的下降链。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω B j c R : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
local_alias "o" => (⟨ω,dj_core_ordinal_l Z ω (hw.isOrdinal k)⟩ : D.Domain)
include hw
variable {t d V L P F : D.Domain} {a S : M.Domain}
variable (w : Dj_window_model_d l o t P F V d L)
  (src : Smem_d I c B R) (map : Smap_d I ω c d.val B V.val j)
  (m : Lr_map_d k ω B j []) (at' : Rd_entry_d a t.val j) (sp : Rd_entry_d S P.val j)
local_alias "N" => rt_model_l B m.ne_l
local_alias "p" => (KPi.models_iff_l.mp m.native).1
local_alias "z" => (⟨ω,m.omega⟩ : N.Domain)
local_alias "b" => (⟨a,m.src_l at'⟩ : N.Domain)
local_alias "u" => (⟨S,m.src_l sp⟩ : N.Domain)
local_alias "im" => dj_core_inner_l Z ω
include w src map m at' sp

private theoremₛ dj_window_layers_l : Dj_basis_layers_d p z b u := by
  have ho := dj_core_omega_l Z hw
  let ρ : Env N 3 := ⟨Fin.cases z (Fin.cases b (fun _ => u)),fun _ => z⟩
  let η : Env D 3 := ⟨Fin.cases o (Fin.cases t (fun _ => P)),fun _ => o⟩
  have eq := map.inner_sat_l e im.inj im.full W Z (o := o) hw w.trans src w.model m.ne_l
    (dj_basis_layers_m .newest (.bound 1) (.bound 2)) (by simp -implicitDefEqProofs) w.layers
    ρ η (Fin.cases (m.omega_l Z hw) (Fin.cases at' (fun _ => sp)))
  exact (dj_basis_layers_sat_l p ρ .newest (.bound 1) (.bound 2)).mp
    (eq.mpr ((dj_basis_layers_sat_l l η .newest (.bound 1) (.bound 2)).mpr
      (w.basis.pool_l (dj_core_zfc_l C hw) ho w.height.1)))

private theoremₛ dj_window_built_l {x y} (xy : Rd_entry_d x y j) (yf : M.mem y F.val) :
    Dj_built_d p z b u (⟨x,m.src_l xy⟩ : N.Domain) := by
  let r : N.Domain := ⟨x,m.src_l xy⟩
  let q : D.Domain := ⟨y,F.property.transitive_l Z yf⟩
  let ρ : Env N 4 := ⟨Fin.cases z (Fin.cases b (Fin.cases u (fun _ => r))),fun _ => z⟩
  let η : Env D 4 := ⟨Fin.cases o (Fin.cases t (Fin.cases P (fun _ => q))),fun _ => o⟩
  have eq := map.inner_sat_l e im.inj im.full W Z (o := o) hw w.trans src w.model m.ne_l
    (dj_built_m .newest (.bound 1) (.bound 2) (.bound 3)) (by simp -implicitDefEqProofs)
    w.bounds ρ η (Fin.cases (m.omega_l Z hw) (Fin.cases at' (Fin.cases sp (fun _ => xy))))
  exact (dj_built_sat_l p ρ .newest (.bound 1) (.bound 2) (.bound 3)).mp
    (eq.mpr ((dj_built_sat_l l η .newest (.bound 1) (.bound 2) (.bound 3)).mpr (w.rows q yf)))

theoremₛ Dj_window_model_d.image_l :
    Dj_front_d k ω a S ∧ M.MemberSubset S P.val ∧
    (∀ x, Dj_built_d k ω a S x → M.mem x B) ∧
    ∀ x y, Rd_entry_d x y j → M.mem y F.val → Dj_core_d k ω x ∧ Dj_built_d k ω a S x := by
  have pool := dj_window_layers_l C hw w src map m at' sp
  have basis := w.basis.absolute_l Z hw
  have lt := (KP.kp_limit_image_l l k e im.inj im.full).mp w.height
  have lim := (m.limit_l Z hw at').mpr lt
  have front := pool.2.1.front_l Z hw m basis lim sp
  have sub : M.MemberSubset a t.val := map.ordinal_le_l Z hw m.trans
    (image_transitive_l e im.full w.trans) src (image_smem_l e im.inj im.full l k w.model) at' lim.1
  refine ⟨front,fun s ss => (basis s).mpr ((front s ss).1.mono_l sub),?_,?_⟩
  · rintro x ⟨i,ia,q,qa,A,T,Y,f,as',tc,lv,xy⟩
    obtain_dep ⟨v,eq,_⟩ := pool.recover_l C hw m basis sp lim ia qa f as' tc lv
    exact m.trans Y (eq ▸ v.property) x xy
  intro x y xy yf
  obtain_dep ⟨i,ia,q,qa,A,T,Y,f,as',tc,lv,xv⟩ := dj_window_built_l C hw w src map m at' sp xy yf
  have fr := pool.front_image_l C hw m basis sp lim ia f as'
  have ei : Function.Injective (Subtype.val : N.Domain → M.Domain) := fun _ _ eq => Subtype.ext eq
  have full := rt_model_full_l m.trans m.ne_l
  have trace := tc.image_l m.native (ZF.models_kpi_l Z) Subtype.val ei full
  have level := Relative.ja_value_image_l Subtype.val ei full lv
  obtain_dep ⟨r,U,slice,seed⟩ := fr.core_l C hw (lim.1.mem ia)
  refine ⟨⟨r,U,slice,Dj_mouse_construct_d.mono_l Z seed
    ⟨T.val,trace,q.val,Y.val,⟨lim.1.mem qa,level⟩,xv⟩⟩,i.val,ia,q.val,qa,A.val,T.val,Y.val,fr,
    fun t ta => as' ⟨t,m.trans A.val A.property t ta⟩ ta,trace,level,xv⟩

end YesMetaZFC.SetTheory.InnerModel
