import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchOrdinalLimit

/-! # 原序数商的良基初段与最小坏序数 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 严格前驱集中每个非空实际子集都有最小元。 -/
set_predicate It_wp_d / it_wp_m (O V x) in M using Z.1 :=
  ⟪∀ A, (∃ a, a ∈ A) → (∀ a ∈ A, a ∈ O ∧ rd_entry0_sat_l(a,x,V)) →
    (∃ a ∈ A, ∀ b ∈ A, ¬ rd_entry0_sat_l(b,a,V))⟫

structure It_ordinal_cut_d (O V W D : M.Domain) : Prop where
  good : ∀ x, M.mem x W ↔ M.mem x O ∧ It_wp_d O V x
  bad : ∀ x, M.mem x D ↔ M.mem x O ∧ ¬ It_wp_d O V x
  nonempty : ∃ x, M.mem x D
  up : ∀ a b, M.mem a D → M.mem b O → Rd_entry_d a b V → M.mem b D
  down : ∀ a, M.mem a D → ∃ b, M.mem b D ∧ Rd_entry_d b a V

private theorem it_cut_min_l {O V A x : M.Domain} (lin : M.IsSetCodedLinearOrder I V O)
    (sub : M.MemberSubset A O) (hx : M.mem x A) (good : It_wp_d O V x) :
    ∃ y, M.mem y A ∧ ∀ a, M.mem a A → ¬ Rd_entry_d a y V := by
  let ρ : Env M 2 := ⟨Fin.cases x (fun _ => V),fun _ => x⟩
  let φ : UnarySchema 2 := {code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)}
  obtain ⟨B,spec⟩ := ZF.separation_exists_d Z φ ρ A
  have read a : M.mem a B ↔ M.mem a A ∧ Rd_entry_d a x V :=
    (spec a).trans (and_congr_right fun _ => readₛ rd_entry0_sat_l Z.1 (ρ.push a) ..)
  by_cases nonempty : ∃ a, M.mem a B
  · obtain ⟨y,hy,least⟩ := good B nonempty (fun a ha =>
      ⟨sub a ((read a).mp ha).1,((read a).mp ha).2⟩)
    obtain ⟨yA,yx⟩ := (read y).mp hy
    refine ⟨y,yA,fun a aA ay => least a ((read a).mpr ⟨aA,?_⟩) ay⟩
    exact lin.2.1.2 a (sub a aA) y (sub y yA) x (sub x hx) ay yx
  · exact ⟨x,hx,fun a aA ax => nonempty ⟨a,(read a).mpr ⟨aA,ax⟩⟩⟩

/-- 由真实坏迹分离出良基初段和无最小元的补段。 -/
theorem It_ordinal_trace_d.cut_l {ω B Q G f q O V : M.Domain} (hw : M.IsOmega ω)
    (trace : It_ordinal_trace_d ω B Q G f) (lim : It_ordinal_limit_d Z B Q G q O V) :
    ∃ W D, It_ordinal_cut_d O V W D := by
  let ρ : Env M 2 := ⟨Fin.cases V (fun _ => O),fun _ => O⟩
  let φ : UnarySchema 2 := {code := closedₛ it_wp_m (.bound 2) (.bound 1) .newest}
  have sat x : φ.denote ρ x ↔ It_wp_d O V x := readₛ it_wp_sat_l Z (ρ.push x) ..
  obtain ⟨W,ws⟩ := ZF.separation_exists_d Z φ ρ O
  obtain ⟨D,ds⟩ := ZF.separation_exists_d Z φ.neg ρ O
  have read x : M.mem x D ↔ M.mem x O ∧ ¬ It_wp_d O V x :=
    (ds x).trans (and_congr_right fun _ => not_congr (sat x))
  obtain ⟨A,sub,⟨a,ha⟩,descending⟩ := trace.bad_range_l Z hw lim
  have no : ¬ It_wp_d O V a := fun p => by
    obtain ⟨b,hb,least⟩ := it_cut_min_l Z lim.linear sub ha p
    obtain ⟨c,hc,cb⟩ := descending b hb
    exact least c hc cb
  refine ⟨W,D,fun x => (ws x).trans (and_congr_right fun _ => sat x),read,
    ⟨a,(read a).mpr ⟨sub a ha,no⟩⟩,?_,?_⟩
  · intro a b aD bO ab
    obtain ⟨aO,notA⟩ := (read a).mp aD
    apply (read b).mpr
    refine ⟨bO,fun wb => notA fun S ne subS => wb S ne (fun x hx => ?_)⟩
    obtain ⟨xO,xa⟩ := subS x hx
    exact ⟨xO,lim.linear.2.1.2 x xO a aO b bO xa ab⟩
  · intro a aD
    obtain ⟨_,notA⟩ := (read a).mp aD
    apply Classical.byContradiction
    intro none
    apply notA
    intro S ⟨x,hx⟩ subS
    have xw : It_wp_d O V x := by
      apply Classical.byContradiction
      intro no
      exact none ⟨x,(read x).mpr ⟨(subS x hx).1,no⟩,(subS x hx).2⟩
    exact it_cut_min_l Z lim.linear (fun x hx => (subS x hx).1) hx xw

/-- 在结点 i 有代表、且进入原序数商坏段的序数。 -/
set_predicate It_ob_d / it_ob_m (B Q q D i x) in M using Z.1 :=
  ⟪∃ a ∈ D, it_ov_sat_l(B,Q,q,i,x,a)⟫

set_predicate It_omin_d / it_omin_m (B Q q D i x) in M using Z.1 :=
  ⟪it_ob_sat_l(B,Q,q,D,i,x) ∧ ∀ y ∈ x, ¬ it_ob_sat_l(B,Q,q,D,i,y)⟫

/-- 全部实际结点的最小坏序数构成同一个地面图。选择在各结点的序数内进行。 -/
theorem It_ordinal_cut_d.minima_l {B Q G q O V W D : M.Domain}
    (lim : It_ordinal_limit_d Z B Q G q O V) (cut : It_ordinal_cut_d O V W D) :
    ∃ A F, M.IsSetFunctionFromTo I F B A ∧
      ∀ i x, Rd_entry_d i x F ↔ M.mem i B ∧ It_omin_d B Q q D i x := by
  let ρ : Env M 4 := ⟨fun i => [D,q,Q,B].get i,fun _ => B⟩
  let φ : BinarySchema 4 := {code := closedₛ it_omin_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have sat i x : φ.denote ρ i x ↔ It_omin_d B Q q D i x := readₛ it_omin_sat_l Z ((ρ.push i).push x) ..
  have ordinal {i x} (bad : It_ob_d B Q q D i x) : M.IsOrdinal x := bad.elim fun _ h => h.2.2.1
  have total i (hi : M.mem i B) : ∃ x, φ.denote ρ i x := by
    obtain ⟨a,ha⟩ := cut.nonempty
    obtain ⟨x,b,xb,ab⟩ := lim.cofinal i hi a ((cut.bad a).mp ha).1
    have hit : It_ob_d B Q q D i x := ⟨b,cut.up a b ha ((lim.carrier b).mpr ⟨i,x,xb⟩) ab,xb⟩
    let ψ : UnarySchema 5 := {code := closedₛ it_ob_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
    have read y : ψ.denote (ρ.push i) y ↔ It_ob_d B Q q D i y := readₛ it_ob_sat_l Z ((ρ.push i).push y) ..
    obtain ⟨y,_,hy,my⟩ := ZF.ordinal_min_l Z ψ (ρ.push i) (ordinal hit) ((read x).mpr hit)
    exact ⟨y,(sat i y).mpr ⟨(read y).mp hy,fun z hz zr => my z hz ((read z).mpr zr)⟩⟩
  have unique i a b (ha : φ.denote ρ i a) (hb : φ.denote ρ i b) : a = b := by
    obtain ⟨aD,amin⟩ := (sat i a).mp ha
    obtain ⟨bD,bmin⟩ := (sat i b).mp hb
    rcases (ordinal aD).trichotomy Z.1 (ordinal bD) (KP.difference_exists_d (ZF.modelsKP Z))
      (KP.intersection_exists_d (ZF.modelsKP Z) a b) with eq | lt | gt
    · exact Z.1.eq_of_same_members a b eq
    · exact (bmin a lt aD).elim
    · exact (amin b gt bD).elim
  obtain ⟨A,range⟩ := ZF.exists_functionalImage Z φ ρ B total unique
  obtain ⟨F,ff,fs⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ total (fun i _ => unique i)
    (fun i x hi hx => (range x).mpr ⟨i,hi,hx⟩)
  exact ⟨A,F,ff,fun i x => (fs i x).trans (and_congr_right fun _ => sat i x)⟩

end YesMetaZFC.SetTheory.LargeCardinal
