import YesMetaZFC.SetTheory.Pmax.Closure.HereditaryCore

/-! # 原始行中从良基成员域读回有限深度的实际对象 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

/-- 在原成员关系下，从已知初段上升有限层。每一层包含前一层的全部成员。 -/
noncomputable def Cl_support_d (W R H : M.Domain) : Nat → M.Domain → Prop
  | 0, x => M.mem x H
  | n+1, x => M.mem x W ∧ ∀ y, M.mem y W → Rd_entry_d y x R → Cl_support_d W R H n y

theorem cl_support_step_l {W R H : M.Domain} (init : Cl_initial_d H W R)
    {n : Nat} {x : M.Domain} (hx : Cl_support_d W R H n x) : Cl_support_d W R H (n+1) x := by
  induction n generalizing x with
  | zero => exact ⟨init.1 x hx,fun y yw yx => init.2 x hx y yw yx⟩
  | succ n ih => exact ⟨hx.1,fun y yw yx => ih (hx.2 y yw yx)⟩

theorem cl_support_mono_l {W R H : M.Domain} (init : Cl_initial_d H W R)
    {m n : Nat} (mn : m ≤ n) {x : M.Domain} (hx : Cl_support_d W R H m x) : Cl_support_d W R H n x := by
  induction mn with
  | refl => exact hx
  | step _ ih => exact cl_support_step_l init ih

variable (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

private set_predicate Cl_next0_d / cl_next0_m (W R D x) in M using (Extensional M) :=
  ⟪∀ y ∈ W, rd_entry0_sat_l(y,x,R) → y ∈ D⟫

include Z in
/-- 每层由实际分离得到。若指定子集命中前一层，用其交取极小元；否则任一元素已极小。 -/
theorem cl_support_set_l {W R H : M.Domain} (init : Cl_initial_d H W R) (wf : Wf_rel_d H R) (n : Nat) :
    ∃ D, (∀ x, M.mem x D ↔ Cl_support_d W R H n x) ∧ Cl_initial_d D W R ∧ Wf_rel_d D R := by
  induction n with
  | zero => exact ⟨H,fun _ => Iff.rfl,init,wf⟩
  | succ n ih =>
    obtain_dep ⟨D,d,initial,well⟩ := ih
    let φ : Delta0UnarySchema 3 := {
      code := closedₛ cl_next0_m (.bound 1) (.bound 2) (.bound 3) .newest
      delta0 := deltaₛ .forallMem _ (.imp (rd_entry0_delta_l ..) (.mem ..)) }
    let ρ : Env M 3 := ⟨fun i => [W,R,D].get i,fun _ => W⟩
    obtain_dep ⟨E,cut⟩ := KP.separation_exists_d K φ ρ W
    have sat x : φ.toUnarySchema.denote ρ x ↔ ∀ y, M.mem y W → Rd_entry_d y x R → M.mem y D :=
      readₛ cl_next0_sat_l Z.1 ..
    have e x : M.mem x E ↔ M.mem x W ∧ ∀ y, M.mem y W → Rd_entry_d y x R → M.mem y D :=
      (cut x).trans (and_congr_right fun _ => sat x)
    have sub : M.MemberSubset D E := fun x hx => (e x).mpr
      ⟨initial.1 x hx,initial.2 x hx⟩
    have down : Cl_initial_d E W R := ⟨fun x hx => ((e x).mp hx).1,
      fun x hx y yw yx => sub y (((e x).mp hx).2 y yw yx)⟩
    refine ⟨E,fun x => (e x).trans (and_congr_right fun _ =>
      ⟨fun h y yw yx => (d y).mp (h y yw yx),fun h y yw yx => (d y).mpr (h y yw yx)⟩),down,?_⟩
    intro U uE ne
    obtain_dep ⟨A,cap⟩ := KP.intersection_exists_d K U D
    by_cases hA : ∃ y, M.mem y A
    · obtain_dep ⟨y,ya,min⟩ := well A (fun x xa => ((cap x).mp xa).2) hA
      obtain_dep ⟨yu,yd⟩ := (cap y).mp ya
      exact ⟨y,yu,fun x xu xy => min x ((cap x).mpr ⟨xu,initial.2 y yd x (down.1 x (uE x xu)) xy⟩) xy⟩
    · obtain_dep ⟨y,yu⟩ := ne
      exact ⟨y,yu,fun x xu xy =>
        hA ⟨x,(cap x).mpr ⟨xu,((e y).mp (uE y yu)).2 x (down.1 x (uE x xu)) xy⟩⟩⟩

/-- 只在实际初段上从外部良基性读取背景中的最小元判据。 -/
theorem cl_wf_rel_of_well_l {B R : M.Domain}
    (well : WellFounded (fun x y : {a // M.mem a B} => Rd_entry_d x.val y.val R)) : Wf_rel_d B R := by
  rintro U sub ⟨a,au⟩
  have get (x : {a // M.mem a B}) (hx : M.mem x.val U) :
      ∃ y, M.mem y U ∧ ∀ z, M.mem z U → ¬ Rd_entry_d z y R := by
    induction x using well.induction with
    | h x ih =>
      by_cases h : ∃ y, M.mem y U ∧ Rd_entry_d y x.val R
      · obtain_dep ⟨y,yu,yx⟩ := h
        exact ih ⟨y,sub y yu⟩ yx yu
      · exact ⟨x.val,hx,fun y yu yx => h ⟨y,yu,yx⟩⟩
  exact get ⟨a,sub a au⟩ au

/-- 共同 HC 和共同临界初段先合并，再坍塌其实际有限扩张。旧坍塌图在此扩张上保持。 -/
theorem cl_support_collapse_l {W R H B : M.Domain} (ne : ∃ x, M.mem x W)
    (ext : Extensional (smdl_structure_l I (R := R) ne))
    (hc : Cl_initial_d H W R) (hb : Cl_initial_d B W R)
    (wh : Wf_rel_d H R) (wb : Wf_rel_d B R) (n : Nat) :
    ∃ A D Y e, M.IsUnionOfTwo A H B ∧ Cl_initial_d A W R ∧
      (∀ x, M.mem x D ↔ Cl_support_d W R A n x) ∧ Cl_initial_d D W R ∧ Wc_iso_d D R Y e := by
  obtain_dep ⟨P,pp⟩ := KP.exists_pair K H B
  obtain_dep ⟨A,un⟩ := KP.exists_union K P
  have a x : M.mem x A ↔ M.mem x H ∨ M.mem x B := by
    constructor
    · rintro hx
      obtain_dep ⟨y,yp,xy⟩ := (un x).mp hx
      rcases (pp y).mp yp with rfl | rfl
      · exact .inl xy
      · exact .inr xy
    · rintro (xh | xb)
      · exact (un x).mpr ⟨H,(pp H).mpr (.inl rfl),xh⟩
      · exact (un x).mpr ⟨B,(pp B).mpr (.inr rfl),xb⟩
  have asub : M.MemberSubset A W := fun x hx => ((a x).mp hx).elim (hc.1 x) (hb.1 x)
  have adop : Cl_initial_d A W R := ⟨asub,fun x xa y yw yx =>
    (a y).mpr (((a x).mp xa).elim (fun xh => .inl (hc.2 x xh y yw yx)) (fun xb => .inr (hb.2 x xb y yw yx)))⟩
  have aw := cl_initial_wf_l K (D := A) (T := R) fun x xa => by
    rcases (a x).mp xa with xh | xb
    · exact ⟨H,xh,⟨fun y yh => (a y).mpr (.inl yh),fun z zh y ya yz => hc.2 z zh y (asub y ya) yz⟩,wh⟩
    · exact ⟨B,xb,⟨fun y yb => (a y).mpr (.inr yb),fun z zb y ya yz => hb.2 z zb y (asub y ya) yz⟩,wb⟩
  obtain_dep ⟨D,read,down,dw⟩ := cl_support_set_l Z adop aw n
  have ex : Wc_ext_d D R := by
    intro x xd y yd eq
    let S := smdl_structure_l I (R := R) ne
    exact congrArg Subtype.val (ext.eq_of_same_members (⟨x,down.1 x xd⟩ : S.Domain) ⟨y,down.1 y yd⟩ fun t =>
      ⟨fun tx => (eq t.val (down.2 x xd t.val t.property tx)).mp tx,
       fun ty => (eq t.val (down.2 y yd t.val t.property ty)).mpr ty⟩)
  obtain_dep ⟨Y,e,iso⟩ := wc_iso_exists_l K (ZF.separates_l Z) dw ex
  exact_pack ⟨A,D,Y,e,a,adop,read,down,iso⟩

/-- 有序对的两个坐标在同一成员界内时，编码只需在该界上升两层。 -/
theorem cl_support_pair_l {W R H : M.Domain} (ne : ∃ x, M.mem x W)
    {n : Nat} {p x y : (smdl_structure_l I (R := R) ne).Domain}
    (pair : KPair_d (smdl_structure_l I (R := R) ne) p x y)
    (hx : Cl_support_d W R H n x.val) (hy : Cl_support_d W R H n y.val) :
    Cl_support_d W R H (n+2) p.val := by
  let S := smdl_structure_l I (R := R) ne
  refine ⟨p.property,fun a aw ap => ⟨aw,fun b bw ba => ?_⟩⟩
  have eq := (kpair_union_l S pair ⟨b,bw⟩).mp ⟨⟨a,aw⟩,ap,ba⟩
  rcases eq with e | e
  · have eb : b = x.val := congrArg (fun z : S.Domain => z.val) e
    exact eb.symm ▸ hx
  · have eb : b = y.val := congrArg (fun z : S.Domain => z.val) e
    exact eb.symm ▸ hy

end YesMetaZFC.SetTheory.Pmax
