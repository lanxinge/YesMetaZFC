import YesMetaZFC.SetTheory.Ideal.ClubIntersection
import YesMetaZFC.SetTheory.Ideal.ClubNormal

/-! # 平稳集中的自身极限点

用每个序数上方首个平稳集元素定义函数。该函数的非零极限闭点
都是原集合的累积点。再与给定 club 相交，可指定站号的正则共尾度。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {ω μ S T L R D X W F Y A i x y θ P B : M.Domain}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ Oc_stationary_d.self_acc_l (hw : M.IsOmega ω) (wm : M.mem ω μ)
    (reg : M.IsRegularCardinal I μ) (stat : Oc_stationary_d μ S) :
    ∃ j, M.mem j S ∧ Oc_acc_d S j := by
  let φ : BinarySchema 1 := {code := closedₛ .conj (.mem (.bound 1) .newest) (.mem .newest (.bound 2))}
  let ρ : Env M 1 := ⟨fun _ => S,fun _ => S⟩
  have sat i y : φ.denote ρ i y ↔ M.mem i y ∧ M.mem y S := by
    simp only [φ,schema_read,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff]
    rfl
  obtain_dep ⟨g,fn,hit⟩ := zf_least_in_ordinal_l Z φ ρ reg.isCardinal.1 (X := μ) (by
    intro i im
    obtain_dep ⟨T,club,tail⟩ := oc_tail_club_l k reg.isLimitOrdinal im
    obtain_dep ⟨y,ys,yt⟩ := stat.2 T club
    exact ⟨y,stat.1 y ys,(sat i y).mpr ⟨((tail y).mp yt).2,ys⟩⟩)
  obtain_dep ⟨L,club,read⟩ := oc_fn_club_l I Z hw wm reg fn
  obtain_dep ⟨j,js,jl⟩ := stat.2 L club
  obtain ⟨jm,lim,cl⟩ := (read j).mp jl
  have reach i (ij : M.mem i j) : ∃ y, M.mem y j ∧ M.mem i y ∧ M.mem y S := by
    obtain_dep ⟨y,_,iy⟩ := fn.2.1 i (reg.isCardinal.1.transitive j jm _ ij)
    exact ⟨y,cl i y ij iy,(sat i y).mp (hit i y iy).2.2⟩
  obtain_dep ⟨i,ij⟩ := lim.2.1
  obtain_dep ⟨y,yj,_,ys⟩ := reach i ij
  exact ⟨j,js,⟨y,yj,ys⟩,reach⟩
end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ Oc_club_d.cofinal_stationary_l (hw : M.IsOmega ω) (wm : M.mem ω μ)
    (reg : M.IsRegularCardinal I μ) (rt : M.IsRegularCardinal I θ)
    (tm : M.mem θ μ) (club : Oc_club_d μ L) :
    ∃ S, Oc_stationary_d μ S ∧ ∀ i, M.mem i S ↔ M.mem i L ∧ M.IsCofinality I θ i := by
  obtainₛ S,read := ⟪i ∈ L | Formula.satisfies_isCofinality_iff(θ,i)⟫ using I
  refine ⟨S,⟨fun i h => club.1.1 i ((read i).mp h).1,?_⟩,read⟩
  intro D cd
  obtain_dep ⟨T,ct,inter⟩ := oc_inter_club_l I Z hw wm reg club cd
  obtain_dep ⟨i,it,cf⟩ := oc_club_cf_member_l I C reg rt tm ct
  obtain ⟨il,id'⟩ := (inter i).mp it
  exact ⟨i,(read i).mpr ⟨il,cf⟩,id'⟩

end YesMetaZFC.SetTheory.Ideal
