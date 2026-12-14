import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageMoveUltra

/-! # 在提升后的真实层上给出正规测度

新回归函数只需被同一个传递像界包含，而非本身来自旧图。
纤维族和尾段族分别由原层的有界关系收集。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal FilterZF Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω κ δ H W T V m d : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

namespace Dj_bounded_map_d
variable (s : Dj_bounded_map_d H T m) (src : Dj_stage_d δ H W)
  (f : Ra_fin_map_d k H W T V m) (co : Ra_cofinal_d T m) (dd : Rd_entry_d δ d m)
  (vt : M.MemberSubset V T)
include s src f dd

private theoremₛ move_tails_l :
    ∀ x, M.mem x d → ∃ A, M.mem A V ∧ ∀ i, M.mem i A → M.mem x i := by
  obtain_dep ⟨a,oa,lh⟩ := src.level
  obtain_dep ⟨B,bh,tb,db⟩ := ja_transitive_enclosure_l Z lh src.index
  obtain_dep ⟨L,ih,pool⟩ := dj_tail_pool_l k (ja_value_closed_l K oa lh).1 bh tb db
  obtain_dep ⟨L',_,ll⟩ := f.inject.1.2.2 L ih
  obtain_dep ⟨P,P',hp,pp,hp'⟩ := move_cut_l Z f src.level ih ll
  have old := dj_local_tails_l s.source ih src.ultra hp src.tails pool
  let ρ (a b : M.Domain) : Env M 2 := ⟨Fin.cases a (fun _ => b),fun _ => a⟩
  have tr := s.delta (φ := dj_local_tails_m (.bound 0) (.bound 1))
    (.forallMem _ (.existsMem _ (.forallMem _ (.mem ..)))) (dj_local_tails_m_freeClosed _ _ rfl rfl)
    (ρ δ P) (ρ d P') (Fin.cases dd (fun _ => pp))
  have out : Dj_local_tails_d d P' := (dj_local_tails_sat_l (ρ d P') _ _).mp
    (tr.mp ((dj_local_tails_sat_l (ρ δ P) _ _).mpr old))
  intro x xd
  obtain_dep ⟨A,ap,tail⟩ := out x xd
  exact ⟨A,(hp'.1 _ ap).2,tail⟩

include vt co

theoremₛ move_normal_l : Dj_press_down_d T d V := by
  obtain_dep ⟨a,oa,lh⟩ := src.level
  intro A g av gt fn reg
  let ξ : Fin 2 → M.Domain := Fin.cases A (fun _ => g)
  obtain_dep ⟨B,B',bh,tb,db,bb,tb',all⟩ := move_pool_l Z src f co ξ
    (Fin.cases (vt A av) (fun _ => gt))
  obtain_dep ⟨L,ih,fib⟩ := rt_fibers_l k (ja_value_closed_l K oa lh).1 bh tb
  obtain_dep ⟨L',_,ll⟩ := f.inject.1.2.2 L ih
  obtain_dep ⟨P,P',hp,pp,hp'⟩ := move_cut_l Z f src.level bh bb
  obtain_dep ⟨Q,Q',hq,qq,hq'⟩ := move_cut_l Z f src.level ih ll
  let ρ (a b c e : M.Domain) : Env M 4 := ⟨fun i => [a,b,c,e].get i,fun _ => a⟩
  have tr := s.delta (dj_local_normal_delta_l (.bound 0) (.bound 1) (.bound 2) (.bound 3))
    (dj_local_normal_m_freeClosed _ _ _ _ rfl rfl rfl rfl) (ρ δ B P Q) (ρ d B' P' Q')
    (Fin.cases dd (Fin.cases bb (Fin.cases pp (Fin.cases qq (fun i => i.elim0)))))
  have old := dj_local_normal_l k s.source tb bh db ih src.ultra src.normal fib hp hq
  have out : Dj_local_normal_d d B' P' Q' := (dj_local_normal_sat_l Z.1 (ρ d B' P' Q') _ _ _ _).mp
    (tr.mp ((dj_local_normal_sat_l Z.1 (ρ δ B P Q) _ _ _ _).mpr old))
  have range i y (iy : Rd_entry_d i y g) := (rd_entry_transitive_l tb' (all 1) iy).2
  have fg : Fn0_d d B' g := by
    refine ⟨?_,?_,fun i hi y _ v _ iy iv => fn.2.2 i hi y (fn.bound_l iy).2 v (fn.bound_l iv).2 iy iv⟩
    · intro p h
      obtain_dep ⟨i,hi,y,_,e⟩ := fn.1 p h
      exact ⟨i,hi,y,range i y ⟨p,e,h⟩,e⟩
    · intro i hi
      obtain_dep ⟨y,_,iy⟩ := fn.2.1 i hi
      exact ⟨y,range i y iy,iy⟩
  obtain_dep ⟨y,yd,E,eq,val⟩ := out A (hp'.2 A (all 0) av) g (all 1) fg
    (fun i hi v _ iv => reg i v hi iv)
  exact ⟨y,E,yd,(hq'.1 E eq).2,val⟩

theoremₛ move_stage_l (wh : M.MemberSubset W H) : Dj_stage_d d T V :=
  ⟨s.move_level_l Z src f co wh vt,s.ordinal_l Z dd src.ordinal,(s.graph.bound_l dd).2,
    s.move_ultra_l Z src f co dd vt,s.move_normal_l Z src f co dd vt,s.move_tails_l Z src f dd⟩

end Dj_bounded_map_d
end YesMetaZFC.SetTheory.InnerModel
