import YesMetaZFC.SetTheory.Pmax.Closure.HereditaryCode
import YesMetaZFC.SetTheory.OrdinalChoice

/-! # 遗传小集合的实际带根编码及规范编号 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

private set_predicate Cl_hcode_value_d / cl_hcode_value_m (κ z B x) in M :=
  ⟪∃ L η F D R r V g, Oc_square_d(κ,L,η,F) ∧ Cl_hread_d(κ,z,L,F,B,D,R,r) ∧
    wc_iso_sat_l(D,R,V,g) ∧ rd_entry0_sat_l(r,x,g)⟫

include Z in
/-- 原序数配对码逐位固定，解码的关系及指定根由同一个 Ω 子集唯一决定。 -/
private theorem cl_hcode_value_unique_l {κ z B x y : M.Domain}
    (hx : Cl_hcode_value_d κ z B x) (hy : Cl_hcode_value_d κ z B y) : x = y := by
  obtain_dep ⟨L,η,F,D,R,r,V,g,sq,h,iso,rx⟩ := hx
  obtain_dep ⟨L',η',F',D',R',r',V',g',sq',h',iso',ry⟩ := hy
  have l : L' = L := Z.1.eq_of_same_members _ _ (fun p =>
    ((oc_grid_read_l Z.1 (KP.exists_pair K)).mp sq'.2.1 p).trans
      (((oc_grid_read_l Z.1 (KP.exists_pair K)).mp sq.2.1 p).symm))
  subst L'
  have mark a b : Cl_hmark0_d L F B a b ↔ Cl_hmark0_d L F' B a b := cl_hmark_square_l Z sq sq'
  obtain_dep ⟨d,dread,rsub,rread,rr,root,pin⟩ := h
  obtain_dep ⟨d',dread',rsub',rread',rr',root',pin'⟩ := h'
  have ed : D' = D := Z.1.eq_of_same_members _ _ fun a =>
    ⟨fun ha => (dread a (d' a ha)).mpr ((mark a a).mpr ((dread' a (d' a ha)).mp ha)),
      fun ha => (dread' a (d a ha)).mpr ((mark a a).mp ((dread a (d a ha)).mp ha))⟩
  subst D'
  have er : R' = R := Z.1.eq_of_same_members _ _ fun p => by
    refine ⟨fun hp => ?_,fun hp => ?_⟩
    · obtain_dep ⟨i,hi,j,hj,ne,tag,hit⟩ := (rread' p (rsub' p hp)).mp hp
      exact (rread p (rsub' p hp)).mpr ⟨i,hi,j,hj,ne,tag,(mark i j).mpr hit⟩
    · obtain_dep ⟨i,hi,j,hj,ne,tag,hit⟩ := (rread p (rsub p hp)).mp hp
      exact (rread' p (rsub p hp)).mpr ⟨i,hi,j,hj,ne,tag,(mark i j).mp hit⟩
  subst R'
  have e : r' = r := pin r' rr' ((mark z r').mpr root')
  exact wc_value_unique_l Z.1 (ZF.separates_l Z) (iso.well_founded_l K)
    ⟨g,iso.graph_l,rx⟩ ⟨g',iso'.graph_l,e ▸ ry⟩

private set_predicate Cl_hcode_index_d / cl_hcode_index_m (κ z f x i) in M :=
  ⟪∃ B, rd_entry0_sat_l(B,i,f) ∧ Cl_hcode_value_d(κ,z,B,x)⟫

/-- 给定第一不可数幂集的实际序数编号，取最小有效码编号，良序化整个 H(Ω⁺)。 -/
theorem cl_hsmall_wellorder_l {ω Ω μ P f H : M.Domain}
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) (hμ : M.IsHartogsNumber I μ Ω)
    (pow : M.IsPowerSetOf P Ω) (ff : M.IsSetInjectionFromTo I f P μ) (layer : H_d I μ H) :
    ∃ g, M.IsSetInjectionFromTo I g H μ := by
  obtain_dep ⟨z,zero⟩ := KP.exists_empty K
  let ρ : Env M 3 := ⟨fun i => [Ω,z,f].get i,fun _ => Ω⟩
  let φ : BinarySchema 3 := { code := closedₛ cl_hcode_index_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest }
  have read x i : φ.denote ρ x i ↔ Cl_hcode_index_d Ω z f x i := readₛ cl_hcode_index_sat_l Z.1 K ((ρ.push x).push i) ..
  obtain_dep ⟨g,fn,gcode⟩ := ZF.ordinal_uniformize_l Z φ ρ hμ.1 (D := H) (fun x xH => by
    obtain_dep ⟨V,ν,tc,νμ,⟨a,aa⟩⟩ := (layer x).mp xH
    obtain_dep ⟨b,bb⟩ := (hμ.2 ν (hμ.1.mem νμ)).mp νμ
    have small : Cl_hsmall_d K Ω x := ⟨V,tc,ZF.exists_compositionInjection Z I aa bb⟩
    obtain_dep ⟨B,L,η,F,D,R,r,Y,g,bΩ,sq,code,iso,rx,_⟩ := cl_hsmall_encode_l Z hw hΩ zero small
    obtain_dep ⟨i,_,bi⟩ := ff.1.2.2 B ((pow B).mpr bΩ)
    exact ⟨i,(read x i).mpr ⟨B,bi,L,η,F,D,R,r,Y,g,sq,code,iso,rx⟩⟩)
    (fun x i _ h => ((read x i).mp h).elim fun _ z => ff.1.output_mem_of_pairMember z.1)
  refine ⟨g,fn0_function_l K fn,?_⟩
  intro x y i xi yi
  obtain_dep ⟨A,ai,xA⟩ := (read x i).mp (gcode x i xi)
  obtain_dep ⟨B,bi,yB⟩ := (read y i).mp (gcode y i yi)
  exact cl_hcode_value_unique_l Z xA ((ff.2 A B i ai bi).symm ▸ yB)

end YesMetaZFC.SetTheory.Pmax
