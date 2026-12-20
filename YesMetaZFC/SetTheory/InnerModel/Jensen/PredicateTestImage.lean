import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestHull

/-! # 统一求值图的交换性给出测试的双向保持 -/

namespace YesMetaZFC.SetTheory.InnerModel.Spred_s0map_d
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {X A c R Y B d S j p q x y H T : M.Domain} (k : M.Models KP)
local_alias "I" => kp_pair_l k
variable (sx : Spred_d I c X A R) (sy : Spred_d I d Y B S)
  (f : Spred_s0map_d I c R d S j sx.1 sy.1)
  (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
include sx sy f tx ty

theoremₛ num_l (n : Nat) (xy : Rd_entry_d x y j) : Num_d n x ↔ Num_d n y := by
  let ρ (z : M.Domain) : Env M 1 := ⟨fun _ => z,fun _ => z⟩
  have eq := f.base_l I k sx sy tx ty (p := num0_m n (.newest : Term 1))
    (num0_delta_l ..) (num0_closed_l _ _ rfl) (ρ x) (ρ y) (fun _ => xy)
  exact (num0_sat_l k.1 n (ρ x) .newest).symm.trans (eq.trans (num0_sat_l k.1 n (ρ y) .newest))

theoremₛ nonempty_l (xy : Rd_entry_d x y j) : (∃ z, M.mem z x) ↔ ∃ z, M.mem z y := by
  have h : (∀ z, ¬ M.mem z x) ↔ ∀ z, ¬ M.mem z y := f.num_l k sx sy tx ty 0 xy
  exact ⟨fun ⟨z,zx⟩ => Classical.byContradiction fun no =>
    h.mpr (fun w wy => no ⟨w,wy⟩) z zx,fun ⟨z,zy⟩ => Classical.byContradiction fun no =>
      h.mp (fun w wx => no ⟨w,wx⟩) z zy⟩

theoremₛ tag_l {n} (pq : Rd_entry_d p q j) (xy : Rd_entry_d x y j)
    (tag : Ra_tag_d n X p x) : Ra_tag_d n Y q y := by
  obtain_dep ⟨z,zx,num,pair⟩ := tag
  obtain_dep ⟨w,wy,zw⟩ := f.inject.1.2.2 z zx
  exact ⟨w,wy,(f.num_l k sx sy tx ty n zw).mp num,(f.kpair_l k sx sy tx ty zw xy pq).mp pair⟩

theoremₛ tag_preimage_l {n} (pq : Rd_entry_d p q j) (tag : Ra_tag_d n Y q y) :
    ∃ x, Rd_entry_d x y j ∧ Ra_tag_d n X p x := by
  obtain_dep ⟨z,_,num,pair⟩ := tag
  obtain_dep ⟨w,x,wz,xy,src⟩ := f.kpair_preimage_l k sx sy tx ty pq pair
  exact ⟨x,xy,w,f.inject.1.input_mem_of_pairMember wz,(f.num_l k sx sy tx ty n wz).mpr num,src⟩

/-- 输入 p 可以携带任意层内常量；不要求它是固定点。 -/
theoremₛ pos_l (cl : Rd_closed_d X) (h : M.IsSetFunctionFromTo I H X X)
    (t : M.IsSetFunctionFromTo I T Y Y) (comm : Ra_comm_d j H T)
    (pq : Rd_entry_d p q j) (xy : Rd_entry_d x y j) :
    Ra_pos_d X H p x ↔ Ra_pos_d Y T q y := by
  obtain_dep ⟨r,rx,pair⟩ := cl.pair_l k (f.inject.1.input_mem_of_pairMember pq)
    (f.inject.1.input_mem_of_pairMember xy)
  obtain_dep ⟨s,sy',rs⟩ := f.inject.1.2.2 r rx
  have pair' := (f.kpair_l k sx sy tx ty pq xy rs).mp pair
  obtain_dep ⟨u,_,ru⟩ := h.2.2 r rx
  obtain_dep ⟨v,_,sv⟩ := t.2.2 s sy'
  exact (Ra_pos_d.read_l tx h pair ru).trans
    ((f.nonempty_l k sx sy tx ty (comm r s u v rs ru sv)).trans (Ra_pos_d.read_l ty t pair' sv).symm)

end YesMetaZFC.SetTheory.InnerModel.Spred_s0map_d
