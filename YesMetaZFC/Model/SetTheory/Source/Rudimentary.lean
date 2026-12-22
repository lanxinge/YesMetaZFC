import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.FamilyBound

/-! # 传递源模型对 Jensen 有限基封闭

关系的两个坐标都在两次并的结果中。以它们及相应的有限乘积作界，
在已有源内作有界分离即可得到其余各项，无需传递闭包公理。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {ω c X R a b u v f D F g h G y : M.Domain}

theoremₛ Sc_theory_d.rud_l (hw : M.IsOmega ω) (tr : M.TransitiveSet X)
    (src : Smem_d I c X R) (th : Sc_theory_d I ω X R) : Rd_closed_d X := by
  have alg := th.algebra_l I k tr src
  intro o a b u ax bx ux v op
  have cut {o : Rd_sym} (hv : Rd_fun_d o a b u v) {B} (bc : M.mem B X)
      (bound : ∀ t, Rd_mem_d o a b u t → M.mem t B) : M.mem v X := by
    let φ : UnarySchema 3 := { code := closedₛ (rd_member_m o) (.bound 1) (.bound 2) (.bound 3) .newest }
    let ρ : Env M 3 := ⟨fun i => [a,b,u].get i,fun _ => X⟩
    have sat t : φ.denote ρ t ↔ Rd_mem_d o a b u t := by
      simp only [φ,schema_read,rd_member_sat_l k]
      rfl
    obtain_dep ⟨W,wx,test⟩ := sc_separate_source_l I Z hw tr src th φ (by
      simp only [φ,schema_read]
      exact rd_member_delta_l ..) ρ
      (Fin.cases ax (Fin.cases bx (Fin.cases ux (fun i => i.elim0)))) bc
    have eq : W = v := Z.1.eq_of_same_members W v fun t => (test t).trans (Iff.trans
      ⟨fun h => (sat t).mp h.2,fun h => ⟨bound t h,(sat t).mpr h⟩⟩ (hv t).symm)
    exact eq ▸ wx
  have take {o : Rd_sym} (hv : Rd_fun_d o a b u v) {w} (wx : M.mem w X) (h : Rd_fun_d o a b u w) :
      M.mem v X := rd_fun_unique_l Z.1 h hv ▸ wx
  cases o with
  | pair =>
    obtain_dep ⟨p,px,hp⟩ := alg.pair a b ax bx
    exact take op px hp
  | union =>
    obtain_dep ⟨p,px,hp⟩ := alg.union a ax
    exact take op px hp
  | prod =>
    obtain_dep ⟨p,px,hp⟩ := alg.product a b ax bx
    exact take op px fun t => (hp t).trans
      ⟨fun ⟨x,hx,y,hy,h⟩ => ⟨x,y,hx,hy,h⟩,fun ⟨x,y,hx,hy,h⟩ => ⟨x,hx,y,hy,h⟩⟩
  | fibers =>
    obtain_dep ⟨p,px,hp⟩ := alg.fibers a b ax bx
    exact take op px hp
  | opair =>
    obtain_dep ⟨p,px,hp⟩ := alg.kpair_l ax bx
    exact take op px (rd_opair_value_l Z.1 hp)
  | triple =>
    obtain_dep ⟨p,px,hp⟩ := alg.kpair_l bx ux
    obtain_dep ⟨q,qx,hq⟩ := alg.kpair_l ax px
    exact take op qx (rd_triple_value_l Z.1 ⟨p,hp,hq⟩)
  | adj =>
    obtain_dep ⟨p,px,hp⟩ := alg.kpair_l bx ux
    obtain_dep ⟨q,qx,hq⟩ := alg.pair a p ax px
    exact take op qx (rd_adj_value_l Z.1 hp hq)
  | diff => exact cut op ax fun _ h => h.1
  | range =>
    obtain_dep ⟨B,bc,bound⟩ := alg.envelope_l ax
    exact cut op bc fun t ⟨x,h⟩ => (bound x t h).2
  | fiber =>
    obtain_dep ⟨B,bc,bound⟩ := alg.envelope_l ax
    exact cut op bc fun t h => (bound t b h).1
  | mem =>
    obtain_dep ⟨P,px,prod⟩ := alg.product a a ax ax
    exact cut op px fun t ⟨x,y,xa,ya,_,xy⟩ => (prod t).mpr ⟨x,xa,y,ya,xy⟩
  | mid =>
    obtain_dep ⟨B,bc,bound⟩ := alg.envelope_l bx
    obtain_dep ⟨P,px,hp⟩ := alg.product a B ax bc
    obtain_dep ⟨Q,qx,hq⟩ := alg.product B P bc px
    exact cut op qx fun t ⟨x,y,z,ya,xz,p,yz,xp⟩ =>
      (hq t).mpr ⟨x,(bound x z xz).1,p,(hp p).mpr ⟨y,ya,z,(bound x z xz).2,yz⟩,xp⟩
  | last =>
    obtain_dep ⟨B,bc,bound⟩ := alg.envelope_l bx
    obtain_dep ⟨P,px,hp⟩ := alg.product B a bc ax
    obtain_dep ⟨Q,qx,hq⟩ := alg.product B P bc px
    exact cut op qx fun t ⟨x,y,z,za,xy,p,yz,xp⟩ =>
      (hq t).mpr ⟨x,(bound x y xy).1,p,(hp p).mpr ⟨y,(bound x y xy).2,z,za,yz⟩,xp⟩

end YesMetaZFC.SetTheory.Internal
