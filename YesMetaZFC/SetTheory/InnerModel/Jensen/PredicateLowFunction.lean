import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalEnumeration

/-! # 从旧层任意集合出发的部分函数

若较高层尚未增加 κ 的子集，则其中任意一张部分函数在旧域上的
旧序数值都有严格上界。这份界只用一个有界公式核验，可以沿嵌入搬运。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}
variable {A' B' C' D' N' T' X' Z₀ J : M.Domain}

set_predicate Ra_output_bound_d / ra_output_bound_m (D θ f r) in M :=
  ⟪∀ x ∈ D, ∀ y ∈ θ, rd_entry0_sat_l(x,y,f) → y ∈ r⟫

theoremₛ ra_output_bound_delta_l {d} (D θ f r : Term d) :
    (ra_output_bound_m D θ f r).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.mem ..)))

private set_predicate Ra_enumerated_d / ra_enumerated_m (D θ g f z i) in M :=
  ⟪∀ x ∈ D, rd_entry0_sat_l(x,i,g) → ∀ y ∈ θ, rd_entry0_sat_l(x,y,f) →
    Formula.satisfies_extensionalEq_iff_eq(z,y)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Ra_power_cut_d.output_bound_l (hw : M.IsOmega ω) (lk : M.IsLimitOrdinal κ)
    (lim : M.IsLimitOrdinal θ) (lv : Ja_value_d A θ V) (ht : Ra_height_d θ V)
    (kt : M.mem κ θ) (num : Ra_local_size_d κ θ V)
    (cut : Ra_power_cut_d A θ V κ α X) (dv : M.mem D V) (fx : M.mem f X)
    (fn : M.IsSetFunction I f) : ∃ r, M.mem r θ ∧ Ra_output_bound_d D θ f r := by
  rcases KP.ordinal_trichotomy_l k lim.1 cut.ordinal with eq | ta | at'
  · subst α
    have same := ja_value_unique_l K cut.level lv
    obtain_dep ⟨r,rt,bd⟩ := ja_graph_bound_l Z lim.1 lv ht (same ▸ fx)
    exact ⟨r,rt,fun x _ y yt xy => bd x y xy (lim.1.mem yt)⟩
  · have inc := ja_value_mono_l K cut.above lv cut.level
    have tx := ja_value_ordinals_l K cut.ordinal cut.level θ ta
    obtain_dep ⟨T,g,_,tr,dt,gv,inj⟩ := ja_container_l Z hw lim lv ht kt num dv
    let φ : Delta0BinarySchema 4 := {
      code := closedₛ ra_enumerated_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest
      delta0 := deltaₛ .forallMem _ (.imp (rd_entry0_delta_l ..)
        (.forallMem _ (.imp (rd_entry0_delta_l ..) (.atom ..)))) }
    let η : Env M 4 := ⟨fun i => [D,θ,g,f].get i,fun _ => X⟩
    have sat z i : φ.denote η z i ↔ Ra_enumerated_d D θ g f z i := readₛ ra_enumerated_sat_l Z.1 ..
    obtain_dep ⟨p,px,fun',read⟩ := ja_uniform_l Z cut.ordinal cut.level (inc _ ((ht _).mp kt).1)
      tx φ η (Fin.cases (inc _ dv) (Fin.cases tx (Fin.cases (inc _ gv) (Fin.cases fx (fun i => i.elim0))))) (by
        intro i _
        by_cases yes : ∃ x, M.mem x D ∧ Rd_entry_d x i g ∧ ∃ y, M.mem y θ ∧ Rd_entry_d x y f
        · obtain_dep ⟨x,_,xi,y,yt,xy⟩ := yes
          refine ⟨y,yt,(sat _ _).mpr ?_⟩
          intro u _ ui v _ uv
          obtain rfl := inj.2 x u i xi ui
          exact fn.2 x y v xy uv
        · exact ⟨κ,kt,(sat _ _).mpr fun x xd xi y yt xy => (yes ⟨x,xd,xi,y,yt,xy⟩).elim⟩)
    obtain_dep ⟨r,rt,bd⟩ := cut.bounded_l Z hw lk lim.1 lv lim ht kt num px (fn0_function_l k fun').1
    refine ⟨r,rt,?_⟩
    intro x xd y yt xy
    obtain_dep ⟨i,ik,xi⟩ := inj.1.2.2 x (tr D dt x xd)
    obtain_dep ⟨z,zt,iz⟩ := fun'.2.1 i ik
    exact (sat z i).mp (read _ _ iz) x xd xi y yt xy ▸ bd i z ik zt iz
  · exact (KP.mem_irrefl_d k α (cut.above α at')).elim

end YesMetaZFC.SetTheory.InnerModel
