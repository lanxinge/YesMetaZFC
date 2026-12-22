import YesMetaZFC.SetTheory.Descriptive.Selection.Clique
import YesMetaZFC.Model.SetTheory.EnumeratedChoice
import YesMetaZFC.SetTheory.CountableChain
import YesMetaZFC.SetTheory.FunctionRetraction

/-! # 可数要求下逐一实现核中的每个部分解

D 可数即可，字母表 A 和候选族 P 可以任意大。相容性只看两个点，
所以递增链的并保留它。不同的点允许由不同的选择实现。
-/

namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {P D U V B R A X Y G H T S E W L N J Q : M.Domain}
variable {ω μ θ ι κ ν ξ γ α β η ζ σ τ δ π i j a b x y z t u v p q r s g h k' F f e d c : M.Domain}

private set_predicate Dpc_hit_d / dpc_hit_m (p d q) in M :=
  ⟪p ⊆ q ∧ ∃ x ∈ q, x ∈ d⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (dc : Dc_d I ω) (sm : M.CardinalLessOrEqual I D ω)
    (pool : Dpc_pool_d A R P) (hist : Dpc_kernel_d P D U α B F)
include hw dc sm pool hist

theoremₛ Dpc_kernel_d.realize_l (pu : M.mem p U) :
    ∃ S, Dpc_select_d A R D S ∧ M.MemberSubset p S := by
  have valid {q} (qu : M.mem q U) := (pool.2 q (hist.2.2.1 _ qu)).1
  by_cases yes : ∃ d, M.mem d D
  case neg => exact ⟨p,⟨valid pu,fun _ h => (yes ⟨_,h⟩).elim⟩,fun _ t => t⟩
  obtain_dep ⟨d,dd⟩ := yes
  obtain_dep ⟨g,inj⟩ := sm
  obtain_dep ⟨e,fe,back⟩ := ZF.injection_retract_l I Z inj (fun _ t => t) dd
  let φ : UnarySchema 2 := {code := closedₛ dpc_hit_m (.bound 2) (.bound 1) .newest}
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => p⟩
  have sat p d q : φ.denote ((ρ.push p).push d) q ↔ Dpc_hit_d p d q := readₛ dpc_hit_sat_l ..
  obtain_dep ⟨f,fn,zero,step⟩ := dc.parameter_l I Z hw φ ρ fe pu (by
    intro q a qu ad
    obtain_dep ⟨r,ru,more⟩ := hist.2.2.2.1 q qu a ad
    exact ⟨r,ru,(sat q a r).mpr more⟩)
  have inc := ZF.cc_increasing_of_successor_l I Z hw fn (by
    intro i j q r ij iq jr
    obtain_dep ⟨a,_,ia⟩ := fe.2.2 i (fn.input_mem_of_pairMember iq)
    exact ((sat q a r).mp (step i j q r ij iq jr a ia)).1)
  obtainₛ G,ran := ⟪ranₛ(f)⟫ via fn
  obtainₛ S,un := ⟪⋃G⟫
  have below {i q} (iq : Rd_entry_d i q f) : M.MemberSubset q S :=
    fun x h => (un x).mpr ⟨q,(ran _).mpr ⟨i,iq⟩,h⟩
  have read {x} (xs : M.mem x S) : ∃ i q, Rd_entry_d i q f ∧ M.mem x q := by
    obtain_dep ⟨q,qg,xq⟩ := (un x).mp xs
    obtain_dep ⟨i,iq⟩ := (ran q).mp qg
    exact ⟨i,q,iq,xq⟩
  obtain_dep ⟨o,empty,_⟩ := hw.1.1
  refine ⟨S,⟨⟨?_,?_⟩,?_⟩,below (zero o empty)⟩
  · intro x xs
    obtain_dep ⟨i,q,iq,xq⟩ := read xs
    exact (valid (fn.output_mem_of_pairMember iq)).1 _ xq
  · intro x xs y ys
    obtain_dep ⟨i,q,iq,xq⟩ := read xs
    obtain_dep ⟨j,r,jr,yr⟩ := read ys
    have vq := valid (fn.output_mem_of_pairMember iq)
    have vr := valid (fn.output_mem_of_pairMember jr)
    rcases (hw.isOrdinal k).compare_eq_l Z.1 (fn.input_mem_of_pairMember iq)
        (fn.input_mem_of_pairMember jr) with eq | ij | ji
    · subst j
      exact vq.2 _ xq _ (fn.1.2 _ _ _ jr iq ▸ yr)
    · exact vr.2 _ (inc _ _ _ _ ij iq jr _ xq) _ yr
    · exact vq.2 _ xq _ (inc _ _ _ _ ji jr iq _ yr)
  · intro a ad
    obtain_dep ⟨i,iw,ai⟩ := inj.1.2.2 _ ad
    obtain_dep ⟨j,ij,jw⟩ := hw.1.2 _ iw
    obtain_dep ⟨q,_,iq⟩ := fn.2.2 _ iw
    obtain_dep ⟨r,_,jr⟩ := fn.2.2 _ jw
    obtain_dep ⟨x,xr,xa⟩ := ((sat q a r).mp (step _ _ _ _ ij iq jr a (back _ _ ai))).2
    exact ⟨x,below jr _ xr,xa⟩

theoremₛ Dpc_kernel_d.points_l (un : M.IsUnionOf X U) (x : M.Domain) :
    M.mem x X ↔ ∃ S, Dpc_select_d A R D S ∧ M.mem x S := by
  constructor
  · intro h
    obtain_dep ⟨p,pu,xp⟩ := (un x).mp h
    obtain_dep ⟨S,ok,sub⟩ := hist.realize_l Z hw dc sm pool pu
    exact ⟨S,ok,sub _ xp⟩
  · rintro ⟨S,ok,xs⟩
    obtain_dep ⟨o,op,empty⟩ := pool.1
    obtain_dep ⟨p,pp,ps,_,xp⟩ := ok.extend_l pool op (fun _ h => (empty _ h h).elim) xs
    exact (un x).mpr ⟨p,ok.survive_l k pool hist pp ps,xp⟩

end YesMetaZFC.SetTheory.Descriptive
