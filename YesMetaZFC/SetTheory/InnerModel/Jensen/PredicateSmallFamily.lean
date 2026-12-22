import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalCompression
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateChoice

/-! # 相对 Jensen 层内的集合编号

用真实属于该层的单射编号，给出取像、有限并与平方的封闭性。
只在有界见证池内选取原像，不预设这一层满足替代或选择。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A a X κ D B U f z : M.Domain}

variable (l : M.Models KP) in
set_predicate Ra_small_d / ra_small_m (κ X B) in M using l.1,(kp_pair_l l) :=
  ⟪B ∈ X ∧ ∃ f ∈ X, Formula.satisfies_isInjectionFromTo_iff(f,B,κ)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (oa : M.IsOrdinal a) (lx : Ja_value_d A a X) (kx : M.mem κ X)
include oa lx kx

theoremₛ ra_small_self_l : Ra_small_d k κ X κ := by
  let φ : Delta0BinarySchema 0 := {
    code := closedₛ Formula.extensionalEq .newest (.bound 1)
    delta0 := deltaₛ .atom .. }
  let e : Env M 0 := ⟨Fin.elim0,fun _ => κ⟩
  have sat i x : φ.denote e x i ↔ i = x := readₛ Formula.satisfies_extensionalEq_iff_eq Z.1 ..
  obtain_dep ⟨f,fx,fn,read⟩ := ja_uniform_l Z oa lx kx kx φ e (fun i => i.elim0)
    (fun i h => ⟨i,h,(sat i i).mpr rfl⟩)
  exact ⟨kx,f,fx,fn0_function_l k fn,fun x y v xv yv =>
    ((sat x v).mp (read x v xv)).trans ((sat y v).mp (read y v yv)).symm⟩

theoremₛ ra_small_single_l (zk : M.mem z κ) {x} (xx : M.mem x X) :
    ∃ S, M.IsSingletonOf S x ∧ Ra_small_d k κ X S := by
  have cl := (ja_value_closed_l K oa lx).1
  obtain_dep ⟨S,sx,s⟩ := cl.exists_l k .pair xx xx xx
  have one : M.IsSingletonOf S x := fun y => (s y).trans ⟨fun e => e.elim id id,Or.inl⟩
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ Formula.extensionalEq (.bound 1) (.bound 2)
    delta0 := deltaₛ .atom .. }
  let e : Env M 1 := ⟨fun _ => z,fun _ => z⟩
  have sat y v : φ.denote e v y ↔ v = z := readₛ Formula.satisfies_extensionalEq_iff_eq Z.1 ..
  obtain_dep ⟨g,gx,fn,_⟩ := ja_uniform_l Z oa lx sx kx φ e
    (fun _ => ja_value_trans_l K lx κ kx z zk) (fun y _ => ⟨z,zk,(sat y z).mpr rfl⟩)
  exact ⟨S,one,sx,g,gx,fn0_function_l k fn,fun y v _ h u =>
    ((one y).mp (fn.bound_l h).1).trans ((one v).mp (fn.bound_l u).1).symm⟩

/-- 对每个像点，在原定义域中取一个实际原像，再沿给定编号复合。 -/
theoremₛ Ra_small_d.image_l (s : Ra_small_d k κ X D) (fx : M.mem f X)
    (fn : Fn0_d D U f) :
    ∃ R, M.IsRangeOf I R f ∧ Ra_small_d k κ X R := by
  obtain_dep ⟨dx,_,ix,inj⟩ := s
  obtain_dep ⟨R,rx,ran⟩ := (ja_value_closed_l K oa lx).1.exists_l k .range fx fx fx
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let e : Env M 1 := ⟨fun _ => f,fun _ => f⟩
  have sat x y : φ.denote e x y ↔ Rd_entry_d x y f := readₛ rd_entry0_sat_l Z.1 ..
  obtain_dep ⟨g,gx,fg,read⟩ := ja_uniform_l Z oa lx rx dx φ e (fun _ => fx) (by
    intro y yr
    obtain_dep ⟨x,xy⟩ := (ran y).mp yr
    exact ⟨x,(fn.bound_l xy).1,(sat x y).mpr xy⟩)
  have gi : M.IsSetInjectionFromTo I g R D := ⟨fn0_function_l k fg,fun y z x yx zx =>
    (fn0_function_l k fn).1.2 x y z ((sat x y).mp (read y x yx)) ((sat x z).mp (read z x zx))⟩
  exact ⟨R,ran,rx,ja_comp_inj_l Z oa lx rx dx kx gx ix gi inj⟩

variable (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal κ)
include hw lim

theoremₛ Ra_small_d.square_l (s : Ra_small_d k κ X D) :
    ∃ B, M.IsCartesianProduct I B D D ∧ Ra_small_d k κ X B := by
  obtain_dep ⟨dx,_,fx,inj⟩ := s
  obtain_dep ⟨B,bx,sq⟩ := ja_prod_l k (ja_value_closed_l K oa lx).1 dx dx
  obtain_dep ⟨Q,_,qx,ix,prod,code⟩ := ja_square_into_l Z hw oa lx lim kx
  obtain_dep ⟨_,gx,map⟩ := ja_square_map_l Z oa lx dx kx bx qx fx inj sq prod
  exact ⟨B,sq,bx,ja_comp_inj_l Z oa lx bx qx kx gx ix map code⟩

/-- 两个编号用不同首坐标标记。交集中的点取任一已有编号均可。 -/
theoremₛ Ra_small_d.union_l (s : Ra_small_d k κ X D) (t : Ra_small_d k κ X B) :
    ∃ U, M.IsUnionOfTwo U D B ∧ Ra_small_d k κ X U := by
  obtain_dep ⟨dx,f,fx,fi⟩ := s
  obtain_dep ⟨bx,g,gx,gi⟩ := t
  obtain_dep ⟨U,ux,u⟩ := (ja_value_closed_l K oa lx).1.union_l k dx bx
  obtain_dep ⟨Q,_,qx,jx,sq,enc⟩ := ja_square_into_l Z hw oa lx lim kx
  obtain_dep ⟨a,ak⟩ := lim.2.1
  obtain_dep ⟨b,bk,ab⟩ := lim.2.2 a ak
  have ne : a ≠ b := fun e => KP.mem_irrefl_d k b (e ▸ ab)
  let φ : Delta0BinarySchema 5 := {
    code := closedₛ Formula.existsMem (.bound 2) (.disj
      (.conj (rd_entry0_m (.bound 1) .newest (.bound 4)) (kpair0_m (.bound 2) (.bound 6) .newest))
      (.conj (rd_entry0_m (.bound 1) .newest (.bound 5)) (kpair0_m (.bound 2) (.bound 7) .newest)))
    delta0 := deltaₛ .existsMem _ (.disj (.conj (rd_entry0_delta_l ..) (kpair0_delta_l ..))
      (.conj (rd_entry0_delta_l ..) (kpair0_delta_l ..))) }
  let ρ : Env M 5 := ⟨fun j => [κ,f,g,a,b].get j,fun _ => κ⟩
  have sat x p : φ.denote ρ p x ↔ ∃ i, M.mem i κ ∧
      (Rd_entry_d x i f ∧ KPair_d M p a i ∨ Rd_entry_d x i g ∧ KPair_d M p b i) := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,Formula.satisfies_disj_iff,
      Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1,kpair0_sat_l Z.1]
    rfl
  have tr := ja_value_trans_l K lx κ kx
  obtain_dep ⟨r,rx,fn,edge⟩ := ja_uniform_l Z oa lx ux qx φ ρ
    (Fin.cases kx (Fin.cases fx (Fin.cases gx (Fin.cases (tr a ak) (Fin.cases (tr b bk) (fun i => i.elim0)))))) (by
      intro x xu
      rcases (u x).mp xu with xd | xb
      · obtain_dep ⟨i,ik,xi⟩ := fi.1.2.2 x xd
        obtain_dep ⟨p,ai⟩ := I.total a i
        exact ⟨p,(sq p).mpr ⟨a,ak,i,ik,ai⟩,(sat x p).mpr ⟨i,ik,.inl ⟨xi,ai⟩⟩⟩
      · obtain_dep ⟨i,ik,xi⟩ := gi.1.2.2 x xb
        obtain_dep ⟨p,bi⟩ := I.total b i
        exact ⟨p,(sq p).mpr ⟨b,bk,i,ik,bi⟩,(sat x p).mpr ⟨i,ik,.inr ⟨xi,bi⟩⟩⟩)
  have ri : M.IsSetInjectionFromTo I r U Q := by
    refine ⟨fn0_function_l k fn,?_⟩
    intro x y p xp yp
    obtain_dep ⟨i,_,left⟩ := (sat x p).mp (edge x p xp)
    obtain_dep ⟨j,_,right⟩ := (sat y p).mp (edge y p yp)
    rcases left with ⟨xi,pi⟩ | ⟨xi,pi⟩ <;> rcases right with ⟨yj,pj⟩ | ⟨yj,pj⟩
    · exact fi.2 x y j ((I.injective pi pj).2 ▸ xi) yj
    · exact (ne (I.injective pi pj).1).elim
    · exact (ne (I.injective pj pi).1).elim
    · exact gi.2 x y j ((I.injective pi pj).2 ▸ xi) yj
  exact ⟨U,u,ux,ja_comp_inj_l Z oa lx ux qx kx rx jx ri enc⟩

end YesMetaZFC.SetTheory.InnerModel
