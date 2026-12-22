import YesMetaZFC.SetTheory.LargeCardinal.Extender.NameTruth

/-! # 由同一张低枚举取得单点名字

设 π 的输入界为 d，ζ=π(d)。若低层中有 h:d→C 满射，
则 π(C) 中每个值都有一个 ζ 以下的单点名字。不要求 d 是 π 的临界点。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}

private set_predicate Eg_first_d / eg_first_m (z d h v s) in M :=
  ⟪∃ u ∈ d, rd_entry0_sat_l(z,u,s) ∧ rd_entry0_sat_l(u,v,h)⟫

private set_predicate Eg_covers_d / eg_covers_m (d C h) in M :=
  ⟪∀ y ∈ C, ∃ i ∈ d, rd_entry0_sat_l(i,y,h)⟫

private set_predicate Eg_single_d / eg_single_m (z d C D h f) in M :=
  ⟪∀ a ∈ D, ∀ i ∈ d, rd_entry0_sat_l(z,i,a) → ∀ y ∈ C, rd_entry0_sat_l(i,y,h) → rd_entry0_sat_l(a,y,f)⟫

private theoremₛ eg_covers_delta_l {n} (d C h : Term n) : (eg_covers_m d C h).IsDelta0 :=
  .forallMem _ (.existsMem _ (rd_entry0_delta_l ..))

private theoremₛ eg_single_delta_l {n} (z d C D h f : Term n) : (eg_single_m z d C D h f).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.forallMem _
    (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))

include Z in
theoremₛ eg_single_support_l (zero : Num_d 0 z) (step : M.SuccessorOf n z) (iz : M.mem i ζ) :
    ∃ a, Co_inj0_d n ζ a ∧ Rd_entry_d z i a := by
  obtainₛ a,fn,read := ⟪n ↦ i ∈ ζ⟫ using I via iz
  have one u (un : M.mem u n) : u = z :=
    ((step u).mp un).elim (fun h => (zero _ h).elim) (Z.1.eq_of_same_members u z)
  exact ⟨a,⟨fn0_of_function_l k fn,fun u hu v hv _ _ _ _ => (one u hu).trans (one v hv).symm⟩,
    (read z i).mpr ⟨step.predecessor_mem,rfl⟩⟩

variable (hw : M.IsOmega ω) (src : Eg_source_d ω d V)
    (map : Ra_delta_map_d k V Y π) (dd : Rd_entry_d d ζ π)
include hw src map dd

theoremₛ eg_single_names_l (cc : Rd_entry_d C C' π)
    (hv : M.mem h V) (fn : Fn0_d d C h) (onto : ∀ y, M.mem y C → ∃ i, Rd_entry_d i y h)
    (yc : M.mem y C') : Eg_named_d ω V π d ζ C y := by
  have dv := map.inject.1.input_mem_of_pairMember dd
  have cv := map.inject.1.input_mem_of_pairMember cc
  obtain_dep ⟨h',_,hh⟩ := map.inject.1.2.2 h hv
  have all : Eg_covers_d d C h := fun x xc => (onto _ xc).imp fun i e => ⟨(fn.bound_l e).1,e⟩
  have out : Eg_covers_d ζ C' h' := by
    transferₛ from all via map.delta using [dd,cc,hh,eg_covers_delta_l] reading eg_covers_sat_l
  obtain_dep ⟨i,iz,iy⟩ := out y yc
  obtain_dep ⟨z,empty,zw⟩ := hw.1.1
  obtain_dep ⟨n,step,nw⟩ := hw.1.2 z zw
  obtain_dep ⟨a,inj,zi⟩ := eg_single_support_l Z (show Num_d 0 z from empty) step iz
  obtain_dep ⟨D,D',_,sp,ds,sp'⟩ := src.spaces_l Z hw map dd nw
  have zv := src.closed.naturals_l Z hw dv _ zw
  have zz := map.natural_l Z hw src.transitive zw zv
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ eg_first_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)) }
  let η : Env M 3 := ⟨fun t => [z,d,h].get t,fun _ => V⟩
  have sat v s : φ.denote η v s ↔ Eg_first_d z d h v s := readₛ eg_first_sat_l Z.1 ..
  obtain_dep ⟨f,fv,fun',read⟩ := src.uniform_l Z nw sp cv φ η
    (Fin.cases zv (Fin.cases dv (Fin.cases hv (fun t => t.elim0)))) (by
      intro s sd
      obtain_dep ⟨u,ud,zu⟩ := ((sp s).mp sd).2.1 z step.predecessor_mem
      obtain_dep ⟨v,vc,uv⟩ := fn.2.1 u ud
      exact ⟨v,vc,(sat v s).mpr ⟨u,ud,zu,uv⟩⟩)
  have proj : Eg_single_d z d C D h f := by
    intro s sd u _ zu v _ uv
    obtain_dep ⟨w,_,sw⟩ := fun'.2.1 s sd
    obtain_dep ⟨r,_,zr,rw⟩ := (sat w s).mp (read s w sw)
    obtain rfl := (fn0_function_l k ((sp s).mp sd)).1.2 z u r zu zr
    exact (fn0_function_l k fn).1.2 u w v rw uv ▸ sw
  obtain_dep ⟨f',_,ff⟩ := map.inject.1.2.2 f fv
  have lift : Eg_single_d z ζ C' D' h' f' := by
    transferₛ from proj via map.delta using [zz,dd,cc,ds,hh,ff,eg_single_delta_l] reading eg_single_sat_l
  exact ⟨n,a,f,⟨nw,inj,fv,D,sp,fun'⟩,f',ff,lift a ((sp' a).mpr inj.1) i iz zi y yc iy⟩

end YesMetaZFC.SetTheory.LargeCardinal
