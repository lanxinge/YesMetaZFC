import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageGate
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreDiagram

/-! # 仅在各自有界部分搬运旧测度

不把旧测度当作载体中的元素。只在真域上作分离：目标迹由全部旧小迹
之像取并。对任一旧参数，其像上的截面恰好等于原截面之像。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal FilterZF Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω κ δ H W T V m d : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

private set_predicate Dj_common_slice_d / dj_common_slice_m (a b c) in M :=
  ⟪∀ y ∈ a, y ∈ b → y ∈ c⟫

variable (e : Extensional M) in
private set_predicate Dj_image_mark_d / dj_image_mark_m (W m y) in M using e :=
  ⟪∃ a u, a ⊆ W ∧ rd_entry0_sat_l(a,u,m) ∧ y ∈ u⟫

namespace Dj_bounded_map_d
variable (s : Dj_bounded_map_d H T m)
include s

private theoremₛ slice_l {a b c x y z} (ax : Rd_entry_d a x m) (by' : Rd_entry_d b y m)
    (cz : Rd_entry_d c z m) : Dj_common_slice_d a b c ↔ Dj_common_slice_d x y z := by
  let φ : Formula 1 3 := dj_common_slice_m (.bound 0) (.bound 1) (.bound 2)
  let ρ (d e f : M.Domain) : Env M 3 := ⟨fun i => [d,e,f].get i,fun _ => d⟩
  have read d e f : Formula.satisfies (ρ d e f) φ ↔ Dj_common_slice_d d e f := dj_common_slice_sat_l ..
  exact (read a b c).symm.trans ((s.delta (φ := φ) (.forallMem _ (.imp (.mem ..) (.mem ..)))
    (dj_common_slice_m_freeClosed _ _ _ rfl rfl rfl) (ρ a b c) (ρ x y z)
    (Fin.cases ax (Fin.cases by' (Fin.cases cz (fun i => i.elim0))))).trans (read x y z))

theoremₛ subset_l {a b x y} (ax : Rd_entry_d a x m) (by' : Rd_entry_d b y m) :
    M.MemberSubset a b ↔ M.MemberSubset x y :=
  ⟨fun sub i h => (s.slice_l ax ax by').mp (fun z hz _ => sub z hz) i h h,
    fun sub i h => (s.slice_l ax ax by').mpr (fun z hz _ => sub z hz) i h h⟩

include Z in
theoremₛ move_trace_l (W : M.Domain) :
    ∃ V, M.MemberSubset V T ∧ Ra_fin_map_d k H W T V m := by
  let ρ : Env M 2 := ⟨Fin.cases W (fun _ => m),fun _ => W⟩
  let φ : UnarySchema 2 := ⟨closedₛ dj_image_mark_m (.bound 1) (.bound 2) .newest⟩
  have sat y : φ.denote ρ y ↔ Dj_image_mark_d W m y := readₛ dj_image_mark_sat_l Z.1 ..
  obtain_dep ⟨V,sep⟩ := ZF.separation_exists_d Z φ ρ T
  have read y : M.mem y V ↔ M.mem y T ∧ Dj_image_mark_d W m y :=
    (sep y).trans (and_congr_right fun _ => sat y)
  refine ⟨V,fun y h => ((read y).mp h).1,⟨fn0_function_l k s.graph,?_⟩,
    fun ax by' => s.member_l ax by',?_,?_,?_⟩
  · intro a b x ax bx
    exact Z.1.eq_of_same_members _ _ fun t =>
      ⟨(s.subset_l ax bx).mpr (fun _ h => h) t,(s.subset_l bx ax).mpr (fun _ h => h) t⟩
  · intro a x ax ta
    let η (a : M.Domain) : Env M 1 := ⟨fun _ => a, fun _ => a⟩
    have test := s.delta (Formula.isTransitive_delta0 (.newest : Term 1))
      (Formula.isTransitive_freeClosed _ rfl) (η a) (η x) (fun _ => ax)
    exact (Formula.satisfies_isTransitive_iff ..).mp (test.mp ((Formula.satisfies_isTransitive_iff ..).mpr ta))
  · intro a b x y ax by' cut
    have bx : M.MemberSubset b a := fun z h => (cut.1 z h).1
    have bw : M.MemberSubset b W := fun z h => (cut.1 z h).2
    refine ⟨fun z zy => ⟨(s.subset_l by' ax).mp bx z zy,(read z).mpr
      ⟨s.target y (s.graph.bound_l by').2 z zy,b,y,bw,by',zy⟩⟩,?_⟩
    intro z zx zv
    obtain_dep ⟨d,w,dw,dw',zw⟩ := ((read z).mp zv).2
    exact (s.slice_l ax dw' by').mp (fun i ia id' => cut.2 i ia (dw i id')) z zx zw
  · intro r a b c d w x y z aw bx cy dz val
    let η (a b c d : M.Domain) : Env M 4 := ⟨fun i => [a,b,c,d].get i, fun _ => a⟩
    let ψ := rd_graph_m r (.bound 0 : Term 4) (.bound 1) (.bound 2) (.bound 3)
    have read' a b c d : Formula.satisfies (η a b c d) ψ ↔ Rd_fun_d r a b c d := rd_graph_sat_l k ..
    have eq := s.delta (φ := ψ) (rd_graph_delta_l ..) (rd_graph_closed_l _ _ _ _ _ rfl rfl rfl rfl)
      (η a b c d) (η w x y z) (Fin.cases aw (Fin.cases bx (Fin.cases cy (Fin.cases dz (fun i => i.elim0)))))
    exact (read' w x y z).mp (eq.mp ((read' a b c d).mpr val))

end Dj_bounded_map_d
end YesMetaZFC.SetTheory.InnerModel
