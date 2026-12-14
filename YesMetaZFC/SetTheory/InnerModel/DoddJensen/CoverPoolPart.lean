import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPoolSeed
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageIdentity

/-! # 部分坍塌是由短鼠池截出的遗传区段

不用把所有生成的小层都放进部分坍塌，而是对传递包及其编号各自取
一个构造见证。这样即使源壳不计算正确的 K 后继也能作双向识别。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A Q U S P E F T x : M.Domain}
  {Φ : List Lr_formula}

noncomputable def dj_pool_tests : List Lr_formula :=
  [⟨3,dj_basis_layers_m .newest (.bound 1) (.bound 2),by simp -implicitDefEqProofs⟩,
   ⟨4,dj_built_m .newest (.bound 1) (.bound 2) (.bound 3),by simp -implicitDefEqProofs⟩,
   dj_basis_seed_formula]

variable (p : M.Models KP) in
set_predicate Dj_pool_part_d / dj_pool_part_m (ω η S x) in M using p,p.1 :=
  ⟪∃ H f, ∃ i ∈ η, Dj_built_d(ω,η,S,H) ∧ Dj_built_d(ω,η,S,f) ∧
    Formula.satisfies_isTransitive_iff(H) ∧ x ∈ H ∧ co_inj0_sat_l(H,i,f)⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
include hw

variable (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
  (bad : Dj_failure_d k ω μ τ T)
  (g : Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ)
include inf hd bad g

theoremₛ Dj_reduction_d.built_l
    (read : ∀ f ∈ dj_pool_tests, f ∈ Φ) (xe : M.mem x E) :
    Dj_built_d k ω η S x := by
  have m := g.toLr_map_d
  have xb := m.trans E (m.src_l g.part) x xe
  obtain_dep ⟨y,xy⟩ := m.value_l xb
  let t : D.Domain := ⟨τ,dj_core_ordinal_l Z τ bad.ordinal⟩
  let d : D.Domain := ⟨δ,dj_core_ordinal_l Z δ hd.1⟩
  have im := dj_core_inner_l Z ω
  have cd := KP.kp_cardinal_reflect_l l k Subtype.val im.inj im.full (a := d) (hd.isCardinal Z I)
  have ct : D.IsCardinal J t := bad.cardinal_l Z hw inf.1.1
  have dt : D.mem d t := bad.successor_below_l (M := M) C hw inf hd
  have wd := (hd.2 ω (hw.isOrdinal k)).mpr inf.2
  have hy := (g.targetPart y).mp ((m.mem_l Z hw xy g.part).mp xe)
  have target := hy.pool_l C hw ct cd wd dt g.basis
  let N := rt_model_l B m.ne_l
  let p := (KPi.models_iff_l.mp m.native).1
  let a : N.Domain := ⟨η,m.src_l g.image⟩
  let z : N.Domain := ⟨ω,m.omega⟩
  let u : N.Domain := ⟨S,m.src_l g.pool⟩
  let v : N.Domain := ⟨x,xb⟩
  obtain_dep ⟨_,_,_,_,lim,_⟩ := g.slice
  let ρ : Env N 3 := ⟨Fin.cases z (Fin.cases a (fun _ => u)),fun _ => z⟩
  let ξ : Env M 3 := ⟨Fin.cases ω (Fin.cases τ (fun _ => P)),fun _ => ω⟩
  have eq := m.sat_l Z hw (read _ (List.mem_cons_self ..)) ρ ξ
    (Fin.cases (m.omega_l Z hw) (Fin.cases g.image (fun _ => g.pool)))
  have pool : Dj_basis_layers_d p z a u := (dj_basis_layers_sat_l p ρ .newest (.bound 1) (.bound 2)).mp
    (eq.mpr ((dj_basis_layers_sat_l k ξ .newest (.bound 1) (.bound 2)).mpr
      (g.basis.pool_l C hw lim.1)))
  let ρ' : Env N 4 := ⟨Fin.cases z (Fin.cases a (Fin.cases u (fun _ => v))),fun _ => z⟩
  let ξ' : Env M 4 := ⟨Fin.cases ω (Fin.cases τ (Fin.cases P (fun _ => y))),fun _ => ω⟩
  have eq' := m.sat_l Z hw (read _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) ρ' ξ'
    (Fin.cases (m.omega_l Z hw) (Fin.cases g.image (Fin.cases g.pool (fun _ => xy))))
  have built : Dj_built_d p z a u v :=
    (dj_built_sat_l p ρ' .newest (.bound 1) (.bound 2) (.bound 3)).mp
      (eq'.mpr ((dj_built_sat_l k ξ' .newest (.bound 1) (.bound 2) (.bound 3)).mpr target))
  obtain_dep ⟨i,ia,q,qa,A',T',Y,f,sub,tc,lv,xv⟩ := built
  have fr := pool.front_image_l C hw m g.basis g.pool ((m.limit_l Z hw g.image).mpr lim) ia f sub
  have ei : Function.Injective (Subtype.val : N.Domain → M.Domain) := fun _ _ e => Subtype.ext e
  have full := rt_model_full_l m.trans m.ne_l
  have tr := tc.image_l m.native (ZF.models_kpi_l Z) Subtype.val ei full
  have ly := Relative.ja_value_image_l Subtype.val ei full lv
  exact ⟨i.val,ia,q.val,qa,A'.val,T'.val,Y.val,fr,
    fun s sa => sub ⟨s,m.trans _ A'.property s sa⟩ sa,tr,ly,xv⟩

omit inf in
theoremₛ Dj_reduction_d.built_image_l (h : Dj_built_d k ω η S x) :
    ∃ y, Rd_entry_d x y j ∧ Dj_core_d k ω y := by
  obtain_dep ⟨i,ia,q,qa,A',T',Y,f,sub,tc,lv,xv⟩ := h
  obtain_dep ⟨Y',yy,c⟩ := g.span.layers ia qa f sub tc lv
  have m := g.toLr_map_d
  obtain_dep ⟨y,xy⟩ := m.value_l (m.trans Y (m.src_l yy) x xv)
  exact ⟨y,xy,c.transitive_l Z ((m.mem_l Z hw xy yy).mp xv)⟩

theoremₛ Dj_reduction_d.pool_part_l
    (read : ∀ f ∈ dj_pool_tests, f ∈ Φ) (x : M.Domain) :
    M.mem x E ↔ Dj_pool_part_d k ω η S x := by
  constructor
  · intro xe
    obtain_dep ⟨H,f,i,he,fe,ie,tr,xh,inj⟩ := g.part_inside_l C hw inf hd bad xe
    exact ⟨H,f,i,ie,g.built_l C hw inf hd bad read he,g.built_l C hw inf hd bad read fe,
      tr,xh,(co_inj0_iff_l k).mpr inj⟩
  rintro ⟨H,f,i,ie,hh,fh,tr,xh,inj⟩
  have m := g.toLr_map_d
  obtain_dep ⟨H',hh',ch⟩ := g.built_image_l C hw hd bad hh
  obtain_dep ⟨f',ff',cf⟩ := g.built_image_l C hw hd bad fh
  obtain_dep ⟨i',ii'⟩ := m.value_l (m.trans η (m.src_l g.image) i ie)
  have num := (lr_injection_l Z hw m hh' ii' ff').mp ((co_inj0_iff_l k).mp inj)
  let φ := Formula.isTransitive (.newest : Term 1)
  let ρ (a : M.Domain) : Env M 1 := ⟨fun _ => a,fun _ => a⟩
  have sat (a : M.Domain) : Formula.satisfies (ρ a) φ ↔ M.TransitiveSet a :=
    Formula.satisfies_isTransitive_iff ..
  have trans := (sat H').mp ((m.delta_l Z hw φ (by simp -implicitDefEqProofs [φ])
    (Formula.isTransitive_delta0 _) (ρ H) (ρ H') (fun _ => hh')).mp ((sat H).mpr tr))
  obtain_dep ⟨y,xy⟩ := m.value_l (m.trans H (m.src_l hh') x xh)
  exact (m.mem_l Z hw xy g.part).mpr ((g.targetPart y).mpr
    ⟨H',i',(m.mem_l Z hw ii' g.image).mp ie,trans,(m.mem_l Z hw xy hh').mp xh, ch,f',cf,num⟩)

end YesMetaZFC.SetTheory.InnerModel
