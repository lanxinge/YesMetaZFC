import YesMetaZFC.SetTheory.LargeCardinal.Iteration.ConeElementary
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportRefinement

/-! # 原关系覆盖锥上的共同有限赋值 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω Y c S j f g P i x a r h H u α B Q T W : M.Domain}
variable {G π O z v y n w : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (diag : It_diagram_d I ω α T O G) (branch : It_branch_d α T B)
    (cone : It_cone_d I ω B O G c Y S H) (out : It_realizer_d Z B O G W Q P)
    (map : It_factor_d k H P Y W π)
include Z diag branch cone out map

omit out map in
/-- 每个有限赋值都能在同一站表示。不要求这站的投影覆盖整个极限。 -/
theoremₛ It_cone_d.tuple_l {n : Nat} (v : Fin n → M.Domain) (inside : ∀ a, M.mem (v a) Y) :
    ∃ i f, Rd_entry_d i f H ∧ ∃ x : Fin n → M.Domain, ∀ a, Rd_entry_d (x a) (v a) f := by
  induction n with
  | zero =>
    haveₛ⟨_,yy⟩ := cone.model.2.1
    haveₛ⟨i,f,_,fi,_⟩ := cone.cover _ yy
    exact ⟨i,f,fi,Fin.elim0,fun a => a.elim0⟩
  | succ n ih =>
    haveₛ⟨i,f,fi,x,xv⟩ := ih (fun a => v a.succ) (fun _ => inside _)
    haveₛ⟨j,g,y,gj,yv⟩ := cone.cover _ (inside 0)
    rcases branch.chain i j ((cone.domain _).mpr ⟨_,fi⟩) ((cone.domain _).mpr ⟨_,gj⟩) with ij | ji
    · haveₛ⟨a,edge⟩ := diag.map_l Z ij
      have sq := cone.toIt_embedding_d.comp_l Z diag branch.subset edge fi gj
      haveₛ⟨z,zv⟩ := ew_tuple_l fun r => (sq.2 _ _).mp (xv r)
      exact ⟨j,g,gj,Fin.cases y z,Fin.cases yv fun r => (zv r).2⟩
    haveₛ⟨a,edge⟩ := diag.map_l Z ji
    have sq := cone.toIt_embedding_d.comp_l Z diag branch.subset edge gj fi
    haveₛ⟨z,_,zv⟩ := (sq.2 _ _).mp yv
    exact ⟨i,f,fi,Fin.cases z x,Fin.cases zv xv⟩

theoremₛ It_factor_d.back_l (fi : Rd_entry_d i f H) (hi : Rd_entry_d i h P)
    (xy : Rd_entry_d x y f) (yw : Rd_entry_d y w π) : Rd_entry_d x w h := by
  have ib := (cone.domain _).mpr ⟨f,fi⟩
  haveₛ⟨_,_,_,ic,mx⟩ := diag.model_l Z (branch.subset _ ib)
  have xx := (cone.elementary _ _ _ _ _ fi ic mx).1.1.input_mem_of_pairMember xy
  haveₛ⟨u,_,xu⟩ := (out.maps _ _ _ _ _ hi ic mx).1.2.1 _ xx
  exact map.graph.1.2 _ _ _ (map.commute fi hi xy xu) yw ▸ xu

theoremₛ It_factor_d.tuple_l {n : Nat} {v w : Fin n → M.Domain}
    (val : ∀ a, Rd_entry_d (v a) (w a) π) :
    ∃ i f h, Rd_entry_d i f H ∧ Rd_entry_d i h P ∧
      ∃ x : Fin n → M.Domain, (∀ a, Rd_entry_d (x a) (v a) f) ∧ ∀ a, Rd_entry_d (x a) (w a) h := by
  haveₛ⟨i,f,fi,x,read⟩ := cone.tuple_l Z diag branch v fun a => map.graph.input_mem_of_pairMember (val a)
  haveₛ⟨h,hi⟩ := (out.domain i).mp ((cone.domain _).mpr ⟨f,fi⟩)
  exact ⟨i,f,h,fi,hi,x,read,fun a => map.back_l Z diag branch cone out fi hi (read a) (val a)⟩

end YesMetaZFC.SetTheory.LargeCardinal
