import YesMetaZFC.SetTheory.Pmax.Parameter.PairedTreeTransport

/-! # 迭代后两侧投影的精确外部识别 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel Descriptive LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l kp

/-- 原枝向上运输；同步排斥秩禁止两份像在目标中争夺同一实数。
    地面的互补覆盖使两个方向都成为精确等式。 -/
theorem ka_paired_projection_move_l {ω X c R Y d S j P Q F G T U D α H P' Q' F' G' T' U' : M.Domain}
    (hw : M.IsOmega ω) (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (src : Smem_d I c X R) (dst : Smem_d I d Y S) (map : Smap_d I ω c d X Y j)
    (ww : Rd_entry_d ω ω j) (pp : Rd_entry_d P P' j) (qq : Rd_entry_d Q Q' j)
    (tt : Rd_entry_d T T' j) (uu : Rd_entry_d U U' j)
    (fp : Fseq_space_d I ω P F) (fq : Fseq_space_d I ω Q G)
    (fp' : Fseq_space_d I ω P' F') (fq' : Fseq_space_d I ω Q' G')
    (dX : M.mem D X) (aX : M.mem α X) (hX : M.mem H X) (rank : Ka_rank_d ω P Q T U D α H)
    (cover : ∀ x, M.IsSetFunctionFromTo I x ω ω → Tp_projection_d I ω ω P F T x ∨ Tp_projection_d I ω ω Q G U x) :
    ∀ x, (Tp_projection_d I ω ω P' F' T' x ↔ Tp_projection_d I ω ω P F T x) ∧
      (Tp_projection_d I ω ω Q' G' U' x ↔ Tp_projection_d I ω ω Q G U x) := by
  obtain ⟨D',_,dd⟩ := map.1.1.2.2 D dX
  obtain ⟨α',_,aa⟩ := map.1.1.2.2 α aX
  obtain ⟨H',_,hh⟩ := map.1.1.2.2 H hX
  have rank' := (ka_rank_move_l Z hw trX trY src dst map ww pp qq tt uu dd aa hh).mp rank
  have wX := map.1.1.input_mem_of_pairMember ww
  intro x
  have pos := Tp_projection_d.smap_l Z hw trX trY src dst map wX pp tt fp fp' (x := x)
  have neg := Tp_projection_d.smap_l Z hw trX trY src dst map wX qq uu fq fq' (x := x)
  have separate := Ka_rank_d.no_overlap_l Z rank' hw fp' fq' (x := x)
  refine ⟨⟨fun h => ?_,pos⟩,⟨fun h => ?_,neg⟩⟩
  · have real := h.elim fun _ h => h.2.2.1
    exact (cover x real).elim id (fun n => (separate h (neg n)).elim)
  · have real := h.elim fun _ h => h.2.2.1
    exact (cover x real).elim (fun p => (separate (pos p) h).elim) id

end YesMetaZFC.SetTheory.Pmax
