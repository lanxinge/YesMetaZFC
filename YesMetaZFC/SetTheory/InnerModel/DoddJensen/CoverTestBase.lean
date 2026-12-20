import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTestEvaluation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestTemplates

/-! # 一级操作及规范序在高阶商中的逐点保持

比较带标记回答的任意一个成员时，把这个成员作为额外坐标加入。
因此空回答的保持也来自逐点真值，不需假设目标端的见证有常值原像。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {R η L a X N r Ξ c E d A D : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {t : Dj_collapse_m k R η L a X N r Ξ} {sx : Spred_d I c X R E} {sy : Spred_d I d t.U A D}
  (law : Dj_pred_los_d t sx sy) {s : Dj_site_m t}
local_alias "Src" => smdl_structure_l I (R := E) sx.1.2.1
local_alias "Dst" => smdl_structure_l I (R := D) sy.1.2.1
variable {α O b β P G S : M.Domain}
local_alias "V" => Dj_val_m s

def Dj_compare_d {l : M.Models KP} (t : Dj_collapse_m l R η L a X N r Ξ) (O P : M.Domain) : Prop :=
  ∀ ⦃s : Dj_site_m t⦄ (x y : Dj_val_m s), x.two_d y (fun a b => Rd_entry_d a b O ↔ Rd_entry_d x.val y.val P)

include law

theoremₛ Dj_val_m.sigma₂_l (x y : V) {φ : Formula 1 2} (pr : Pr_sigma1_d φ) (cl : φ.FreeClosed)
    {Q T : M.Domain → M.Domain → Prop}
    (src : ∀ ρ : Env Src 2, Formula.satisfies ρ φ ↔ Q (ρ.bound 0).val (ρ.bound 1).val)
    (dst : ∀ ρ : Env Dst 2, Formula.satisfies ρ φ ↔ T (ρ.bound 0).val (ρ.bound 1).val) :
    x.two_d y (fun a b => Q a b ↔ T x.val y.val) := by
  let σ : Env Dst 2 := ⟨Fin.cases ⟨x.val,x.inside_l⟩ (fun _ => ⟨y.val,y.inside_l⟩),fun _ => ⟨x.val,x.inside_l⟩⟩
  have test := law.sigma_l Z pr cl s (Fin.cases x.fn (fun _ => y.fn))
    (Fin.cases x.member (fun _ => y.member)) σ (Fin.cases x.out (fun _ => y.out))
  refine test.mono_l fun i hit a b ia ib => ?_
  let ρ : Env Src 2 := ⟨Fin.cases ⟨a,x.mem_l ia⟩ (fun _ => ⟨b,y.mem_l ib⟩),fun _ => ⟨a,x.mem_l ia⟩⟩
  exact (src ρ).symm.trans ((hit ρ (Fin.cases ia (fun _ => ib))).trans (dst σ))

variable (oα : M.IsOrdinal α) (left : Ra_order_value_d R α X O)
  (ob : M.IsOrdinal b) (ly : Ja_value_d A b t.U)
  (oβ : M.IsOrdinal β) (ord : Ra_order_value_d A β t.U P)
include oα left ob ly oβ ord

theoremₛ Dj_pred_los_d.compare_l : Dj_compare_d t O P := by
  intro s x y
  obtain_dep ⟨φ,pr,cl,read⟩ := pr_order_test_l Z
  exact x.sigma₂_l Z law y (Q := fun a b => Rd_entry_d a b O) (T := fun a b => Rd_entry_d a b P)
    pr cl (read t.family.ordinal t.family.level oα left sx) (read ob ly oβ ord sy)

theoremₛ Dj_pred_los_d.flag_l (src : Ra_sw_flag_d k R X O G) (dst : Ra_sw_flag_d k A t.U P S) :
    Dj_tracks_d η X Ξ r t.F t.B G S := by
  obtain_dep ⟨φ,pr,cl,read⟩ := pr_sw_query_test_l Z
  apply dj_tracks_l Z t
  intro s x y hit
  obtain_dep ⟨v,vu,xv⟩ := dst.1.2.2 x.val x.inside_l
  have same z (zu : M.mem z t.U) : M.mem z y.val ↔ M.mem z v := by
    obtain_dep ⟨u,f,g,w,fx,gy,wz,row⟩ := x.extend_l Z y hit zu
    have ask := f.sigma₂_l Z law w (Q := Ra_sw_query_d k R X O) (T := Ra_sw_query_d k A t.U P)
      pr cl (read t.family.ordinal t.family.level oα left sx) (read ob ly oβ ord sy)
    obtain_dep ⟨i,⟨iv,call⟩,test,mem⟩ := u.win.realize_l Z
      (u.win.inter_l Z (u.win.principal_l Z u.coord) row) (u.win.inter_l Z ask (w.member_l Z g))
    obtain_dep ⟨a,_,ia⟩ := f.row_l iv
    obtain_dep ⟨b,_,ib⟩ := g.row_l iv
    obtain_dep ⟨c,cx,ic⟩ := w.row_l iv
    have pair := mem c b ic ib
    have qry := test a c ia ic
    rw [gy,wz] at pair
    rw [fx,wz] at qry
    exact pair.symm.trans (((src.2 a b (call a b ia ib) c).trans (and_iff_right cx)).trans
      (qry.trans ((dst.2 x.val v xv z).trans (and_iff_right zu)).symm))
  have eq := Z.1.eq_of_same_members v y.val fun z =>
    ⟨fun zv => (same z (t.iso.transitive v vu z zv)).mpr zv,
      fun zy => (same z (t.iso.transitive _ y.inside_l z zy)).mp zy⟩
  exact eq ▸ xv

end YesMetaZFC.SetTheory.InnerModel
