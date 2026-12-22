import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMissingRows
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHistoryLocal

/-! # 一个可截取关系的投影缺失时的短 club

用旧层中的单射编号输入。第 z 站只接受已有见证属于 J_z 的输入，
在较早的层级历史和一次谓词截面上读出所有早期站。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω A a X b Y θ κ V Q h L i x y : M.Domain}
variable {α β γ c D E U W C f g : M.Domain}
variable {B P p q r j u v w z ξ η : M.Domain}
variable {H R G t T : M.Domain}

private set_predicate Ra_found_d / ra_found_m (A D f H i z) in M :=
  ⟪∃ Y, ja_value_sat_l(A,z,Y) ∧ ∃ x ∈ D, rd_entry0_sat_l(x,i,f) ∧ ∃ v ∈ Y, rd_entry0_sat_l(x,v,H)⟫

private set_predicate Ra_found_cell_d / ra_found_cell_m (κ a D f Y G S p) in M :=
  ⟪∃ i ∈ κ, ∃ z ∈ a, kpair0_sat_l(p,i,z) ∧ ∃ U ∈ Y, rd_entry0_sat_l(z,U,G) ∧
    ∃ x ∈ D, rd_entry0_sat_l(x,i,f) ∧ ∃ v ∈ U, rd_entry0_sat_l(x,v,S)⟫

private theoremₛ ra_found_cell_delta_l {n} (κ a D f Y G S p : Term n) :
    (ra_found_cell_m κ a D f Y G S p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _ (.conj (rd_entry0_delta_l ..)
    (.existsMem _ (.conj (rd_entry0_delta_l ..) (.existsMem _ (rd_entry0_delta_l ..))))))))

variable (lim : M.IsLimitOrdinal θ) (lx : Ja_value_d A θ X)
  (ht : Ra_height_d θ X) (kt : M.mem κ θ) (dx : M.mem D X) (fx : M.mem f X) (cl : Ra_closed_d H X)
include Z lim lx ht kt dx fx cl

private theoremₛ ja_found_window_l (at' : M.mem a θ) :
    ∃ R, M.mem R X ∧ ∀ i z, M.mem i κ → M.mem z a → (Rd_entry_d i z R ↔ Ra_found_d A D f H i z) := by
  have tr := ja_value_trans_l K lx
  obtain_dep ⟨Y,ly⟩ := ja_value_exists_l K A a
  have yx := ja_value_mem_l K at' ly lx
  obtain_dep ⟨G,gx,hist⟩ := ra_history_local_l Z (lim.1.mem at') ly yx tr (ja_value_closed_l K lim.1 lx)
  obtain_dep ⟨B,bx,prod⟩ := ja_prod_l k cl.1 dx yx
  obtain_dep ⟨S,cut⟩ := ra_cut_exists_l k H B
  have sx := cl.2 B bx S cut
  have keep {x v} (xd : M.mem x D) (vy : M.mem v Y) : Rd_entry_d x v S ↔ Rd_entry_d x v H := by
    exact ⟨fun ⟨p,tag,h⟩ => ⟨p,tag,((ra_cut_iff_l.mp cut p).mp h).2⟩,
      fun ⟨p,tag,h⟩ => ⟨p,tag,(ra_cut_iff_l.mp cut p).mpr ⟨(prod p).mpr ⟨x,xd,v,vy,tag⟩,h⟩⟩⟩
  have kx := ((ht κ).mp kt).1
  have ax := ((ht a).mp at').1
  obtain_dep ⟨Q,qx,box⟩ := ja_prod_l k cl.1 kx ax
  let φ : Delta0UnarySchema 7 := {
    code := closedₛ ra_found_cell_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) .newest
    delta0 := deltaₛ ra_found_cell_delta_l .. }
  let ρ : Env M 7 := ⟨fun j => [κ,a,D,f,Y,G,S].get j,fun _ => X⟩
  have sat p : φ.toUnarySchema.denote ρ p ↔ Ra_found_cell_d κ a D f Y G S p := readₛ ra_found_cell_sat_l Z.1 ..
  obtain_dep ⟨R,rx,read⟩ := ja_separation_l Z lim.1 lx qx φ ρ
    (Fin.cases kx (Fin.cases ax (Fin.cases dx (Fin.cases fx (Fin.cases yx
      (Fin.cases gx (Fin.cases sx (fun j => j.elim0))))))))
  have ty := ja_value_trans_l K ly
  have actual := (ra_history_sound_l Z hist).2
  refine ⟨R,rx,fun i z ik za => ?_⟩
  constructor
  · rintro ⟨p,iz,pr⟩
    obtain_dep ⟨_,_,_,_,tag,U,uy,zu,x,xd,xi,v,vu,xv⟩ := (sat p).mp ((read p).mp pr).2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M iz tag
    exact ⟨U,actual z U zu,x,xd,xi,v,vu,(keep xd (ty _ uy _ vu)).mp xv⟩
  · rintro ⟨U,lu,x,xd,xi,v,vu,xv⟩
    obtain_dep ⟨T,ty',zt⟩ := hist.2.1.2.1 z za
    have eq := ja_value_unique_l K lu (actual z T zt)
    subst U
    obtain_dep ⟨p,tag⟩ := I.total i z
    exact ⟨p,tag,(read p).mpr ⟨(box p).mpr ⟨i,ik,z,za,tag⟩,
      (sat p).mpr ⟨i,ik,z,za,tag,T,ty',zt,x,xd,xi,v,vu,(keep xd (ty _ ty' _ vu)).mpr xv⟩⟩⟩

/-- 不要求每个输入有唯一见证。 -/
theoremₛ ja_missing_projection_l (fn : M.IsSetInjectionFromTo I f D κ)
    (read : ∀ x, M.mem x W ↔ M.mem x D ∧ ∃ v, M.mem v X ∧ Rd_entry_d x v H)
    (out : ¬ M.mem W X) : ∃ C, Ra_approach_d k κ θ X C := by
  obtainₛ E,img := ⟪i ∈ κ | ∃ x ∈ W, rd_entry0_sat_l(x,i,f)⟫
  have no : ¬ M.mem E X := by
    intro ex
    apply out
    apply ja_preimage_mem_l Z lim.1 lx fx ex
    intro x
    constructor
    · intro xw
      obtain_dep ⟨i,ik,xi⟩ := fn.1.2.2 x ((read x).mp xw).1
      exact ⟨i,(img i).mpr ⟨ik,x,xw,xi⟩,xi⟩
    · rintro ⟨i,ie,xi⟩
      obtain_dep ⟨_,y,yw,yi⟩ := (img i).mp ie
      exact (fn.2 x y i xi yi).symm ▸ yw
  obtainₛ P,rel,cell := ⟪i,z ∈ θ | Ra_found_d(A,D,f,H,i,z)⟫ using I
  have it := lim.1.transitive κ kt
  apply ja_missing_rows_l Z lim.1 lx ht lim kt (fun i ie => ((img i).mp ie).1) no (P := P)
  · intro i ik
    constructor
    · intro ie
      obtain_dep ⟨_,x,xw,xi⟩ := (img i).mp ie
      obtain_dep ⟨xd,v,vx,xv⟩ := (read x).mp xw
      obtain_dep ⟨z,zt,Y,ly,vy⟩ := (ja_limit_l K lim lx v).mp vx
      exact ⟨z,zt,(cell i z).mpr ⟨it _ ik,zt,Y,ly,x,xd,xi,v,vy,xv⟩⟩
    · rintro ⟨z,zt,iz⟩
      obtain_dep ⟨_,_,Y,ly,x,xd,xi,v,vy,xv⟩ := (cell i z).mp iz
      have vx := ja_value_trans_l K lx _ (ja_value_mem_l K zt ly lx) v vy
      exact (img i).mpr ⟨ik,x,(read x).mpr ⟨xd,v,vx,xv⟩,xi⟩
  · intro i y z ik zt yz iy
    obtain_dep ⟨_,_,Y,ly,x,xd,xi,v,vy,xv⟩ := (cell i y).mp iy
    obtain_dep ⟨T,lt⟩ := ja_value_exists_l K A z
    have vt := ja_value_trans_l K lt _ (ja_value_mem_l K yz ly lt) v vy
    exact (cell i z).mpr ⟨it _ ik,zt,T,lt,x,xd,xi,v,vt,xv⟩
  · intro a at'
    obtain_dep ⟨R,rx,look⟩ := ja_found_window_l Z lim lx ht kt dx fx cl at'
    exact ⟨R,rx,fun i z ik za => (look i z ik za).trans
      (((cell i z).trans (and_iff_right (it _ ik))).trans (and_iff_right (lim.1.transitive _ at' z za))).symm⟩

end YesMetaZFC.SetTheory.InnerModel
