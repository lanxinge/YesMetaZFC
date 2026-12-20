import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTestPair

/-! # 目标指令在共同坐标上的读法 -/

namespace YesMetaZFC.SetTheory.InnerModel.Dj_val_m
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {R η L a X N r Ξ c E d A Q : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {t : Dj_collapse_m k R η L a X N r Ξ} {src : Spred_d I c X R E} {dst : Spred_d I d t.U A Q}
  (law : Dj_pred_los_d t src dst) {s : Dj_site_m t}
local_alias "Src" => smdl_structure_l I (R := E) src.1.2.1
local_alias "Dst" => smdl_structure_l I (R := Q) dst.1.2.1
variable (x : Dj_val_m s)

theoremₛ num_l (n : Nat) : x.on_d (fun z => Num_d n z ↔ Num_d n x.val) :=
  x.delta₁_l Z (P := Num_d n) (φ := num0_m n .newest) (num0_delta_l ..)
    (num0_closed_l _ _ rfl) (fun ρ => num0_sat_l Z.1 n ρ .newest)

include law

theoremₛ union_l :
    ∃ y : Dj_val_m s, Rd_fun_d .union x.val x.val x.val y.val ∧
      x.two_d y (fun a b => Rd_fun_d .union a a a b) := by
  let φ := rd_graph_m .union (.bound 1 : Term 2) (.bound 1) (.bound 1) .newest
  let σ : Env Dst 1 := ⟨fun _ => ⟨x.val,x.inside_l⟩,fun _ => ⟨x.val,x.inside_l⟩⟩
  have read (v : Dst.Domain) : Formula.satisfies (σ.push v) (pr_base_m φ) ↔
      Rd_fun_d .union x.val x.val x.val v.val :=
    (pr_base_sat_l I k dst t.iso.transitive _ φ (rd_graph_delta_l ..)).trans
      (rd_graph_sat_l k _ .union (.bound 1) (.bound 1) (.bound 1) .newest)
  obtain_dep ⟨v,vu,hv⟩ := (law.closed_l Z).1.exists_l k .union x.inside_l x.inside_l x.inside_l
  obtain_dep ⟨y,hy⟩ := law.witness_l Z (fun _ => x) σ (fun _ => rfl)
    (φ := pr_base_m φ) (.bounded (.pure (rd_graph_delta_l ..)))
    (pr_base_closed_l φ (rd_graph_closed_l _ _ _ _ _ rfl rfl rfl rfl)) ⟨⟨v,vu⟩,(read _).mpr hv⟩
  have target := (read ⟨y.val,y.inside_l⟩).mp hy
  let ψ := rd_graph_m .union (.bound 0 : Term 2) (.bound 0) (.bound 0) (.bound 1)
  have test := x.delta₂_l Z y (φ := ψ) (P := fun u w => Rd_fun_d .union u u u w)
    (rd_graph_delta_l ..) (rd_graph_closed_l _ _ _ _ _ rfl rfl rfl rfl)
    (fun ρ => rd_graph_sat_l k ρ .union (.bound 0) (.bound 0) (.bound 0) (.bound 1))
  exact ⟨y,target,test.mono_l fun _ row _ _ a b => (row _ _ a b).mpr target⟩

/-- 目标输入不是任何指令时，源侧在命中表上也作变量处理。 -/
theoremₛ var_l (var : Ra_tm_var_d k t.U x.val) : x.on_d (Ra_tm_var_d k X) := by
  let φ := ra_tm_head_m (.bound 2 : Term 3) (.bound 1) .newest
  have hd : φ.IsDelta0 := ra_tm_head_delta_l ..
  have cl : φ.FreeClosed := ra_tm_head_m_freeClosed _ _ _ rfl rfl rfl
  let ψ : Formula 1 1 := .existsE (.existsE (pr_base_m φ))
  have pr : Pr_sigma1_d ψ := .existsE (.existsE (.bounded (.pure hd)))
  let σ : Env (Dst) 1 :=
    ⟨fun _ => ⟨x.val,x.inside_l⟩,fun _ => ⟨x.val,x.inside_l⟩⟩
  have no : ¬ Formula.satisfies σ ψ := by
    rintro ⟨u,v,hit⟩
    have chk := (pr_base_sat_l I k dst t.iso.transitive ((σ.push u).push v) φ hd).mp hit
    exact var ⟨u.val,u.property,v.val,v.property,(ra_tm_head_sat_l k _ (.bound 2) (.bound 1) .newest).mp chk⟩
  have test := law.sigma_l Z pr (pr_base_closed_l φ cl) s (fun _ => x.fn) (fun _ => x.member) σ (fun _ => x.out)
  refine test.mono_l ?_
  rintro i ok z iz ⟨u,ux,v,vx,head⟩
  let ρ : Env (Src) 1 :=
    ⟨fun _ => ⟨z,x.mem_l iz⟩,fun _ => ⟨z,x.mem_l iz⟩⟩
  apply no
  apply (ok ρ (fun _ => iz)).mp
  refine ⟨⟨u,ux⟩,⟨v,vx⟩,?_⟩
  exact (pr_base_sat_l I k src (ja_value_trans_l K t.family.level) _ φ hd).mpr
    ((ra_tm_head_sat_l k _ (.bound 2) (.bound 1) .newest).mpr head)

/-- 从目标项码取出同支撑的子项，并在命中表上恢复原指令标号。 -/
theoremₛ op_l {n : Nat} {a b} (op : Sop_d I n x.val a b) :
    ∃ u v : Dj_val_m s, u.val = a ∧ v.val = b ∧ x.three_d u v (Sop_d I n) := by
  obtain_dep ⟨w,z,num,pair,tag⟩ := op
  obtain_dep ⟨_,q,_,eq⟩ := x.unpack_l Z law tag
  subst w
  obtain_dep ⟨u,v,ua,vb⟩ := q.unpack_l Z law pair
  subst a b
  have test := x.delta₃_l Z u v (P := Sop_d I n) (φ := sop0_m n (.bound 0) (.bound 1) (.bound 2))
    (sop0_delta_l ..) (by simp -implicitDefEqProofs) (fun ρ => sop0_sat_l k n ρ (.bound 0) (.bound 1) (.bound 2))
  exact ⟨u,v,rfl,rfl,test.mono_l fun _ ok _ _ _ ix iu iv =>
    (ok _ _ _ ix iu iv).mpr ⟨q.val,z,num,pair,tag⟩⟩

end YesMetaZFC.SetTheory.InnerModel.Dj_val_m
