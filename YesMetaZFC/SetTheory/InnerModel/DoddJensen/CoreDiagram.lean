import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreAbsolute
import YesMetaZFC.Model.SetTheory.LevyReflection.Gaifman

/-! # 传递 K 集合上的相容局部图

局部只需有界初等。要求小图的目标是大图在小载体处的实际取值，
从而并图共尾。类图的公式见证用于在背景内选取最小鼠模型。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω X Y j T W' q x y z : M.Domain}
  {P : M.Domain → M.Domain → M.Domain → Prop} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)

structure Dj_bounded_map_d (X Y j : M.Domain) : Prop where
  source : M.TransitiveSet X
  target : M.TransitiveSet Y
  graph : Fn0_d X Y j
  delta : ∀ {n} {φ : Formula 1 n}, φ.IsDelta0 → φ.FreeClosed → ∀ ρ η : Env M n,
    (∀ i, Rd_entry_d (ρ.bound i) (η.bound i) j) → (Formula.satisfies ρ φ ↔ Formula.satisfies η φ)

def Dj_ult_d (P : M.Domain → M.Domain → M.Domain → Prop) (y : M.Domain) : Prop :=
  ∃ X Y j, P X Y j ∧ M.mem y Y

def Dj_jump_d (P : M.Domain → M.Domain → M.Domain → Prop) (x y : M.Domain) : Prop :=
  ∃ X Y j, P X Y j ∧ Rd_entry_d x y j

structure Dj_diagram_d (p : M.Models KP) (ω : M.Domain)
    (P : M.Domain → M.Domain → M.Domain → Prop) : Prop where
  source : ∀ ⦃X Y j⦄, P X Y j → Dj_core_d p ω X
  localMap : ∀ ⦃X Y j⦄, P X Y j → Dj_bounded_map_d X Y j
  cover : ∀ ⦃x⦄, Dj_core_d p ω x → ∃ X Y j, P X Y j ∧ M.mem x X
  agree : ∀ ⦃X Y j T W q⦄, P X Y j → P T W q → M.MemberSubset X T →
    ∀ x y, Rd_entry_d x y j → Rd_entry_d x y q
  value : ∀ ⦃X Y j T W q⦄, P X Y j → P T W q → M.mem X T → Rd_entry_d X Y q
  code : ∃ (n : Nat) (φ : BinarySchema n) (ρ : Env M n), ∀ x y, φ.denote ρ x y ↔ Dj_jump_d P x y

namespace Dj_bounded_map_d
variable (m : Dj_bounded_map_d X Y j)
include m Z

theoremₛ ordinal_l (xy : Rd_entry_d x y j) (ox : M.IsOrdinal x) : M.IsOrdinal y := by
  have tr := m.delta (n := 1) (φ := KP.ord0_m .newest) (KP.ord0_delta_l ..)
    (by simp -implicitDefEqProofs) ⟨fun _ => x,fun _ => x⟩ ⟨fun _ => y,fun _ => y⟩ (fun _ => xy)
  exact (KP.ord0_sat_l k ..).mp (tr.mp ((KP.ord0_sat_l k ..).mpr ox))

omit Z in
theoremₛ member_l {a b} (xy) (ab : Rd_entry_d a b j) : M.mem x a ↔ M.mem y b := by
  let ρ (c d : M.Domain) : Env M 2 := ⟨Fin.cases c (fun _ => d),fun _ => c⟩
  have tr := m.delta (φ := .mem (.newest : Term 2) (.bound 1)) (.mem ..) ⟨rfl,rfl⟩
    (ρ x a) (ρ y b) (Fin.cases xy (fun _ => ab))
  simp only [Formula.satisfies_mem_iff] at tr
  exact tr

theoremₛ above_l (xy ox) : M.MemberSubset x y := by
  let ρ : Env M 1 := ⟨fun _ => j,fun _ => j⟩
  let φ : UnarySchema 1 := ⟨closedₛ .imp (KP.ord0_m .newest) (.forallE
    (.imp (rd_entry0_m (.bound 1) .newest (.bound 2)) (Formula.subset (.bound 1) .newest)))⟩
  have read a : φ.denote ρ a ↔ M.IsOrdinal a → ∀ b, Rd_entry_d a b j → M.MemberSubset a b := by
    simp only [φ,schema_eval,Formula.satisfies_imp_iff,KP.ord0_sat_l k,
      Formula.satisfies_forall_iff,rd_entry0_sat_l Z.1,Formula.satisfies_subset_iff]
    rfl
  apply (read x).mp (ZF.mem_ind_l M Z I φ ρ ?_ x) ox y xy
  intro a ih
  apply (read a).mpr
  intro oa b ab c ca
  obtain_dep ⟨d,_,cd⟩ := m.graph.2.1 c (m.source a (m.graph.bound_l ab).1 c ca)
  exact ordinal_down_l k (oa.mem ca) (m.ordinal_l Z ab oa)
    ((read c).mp (ih c ca) (oa.mem ca) d cd) ((m.member_l cd ab).mp ca)

include hw in
theoremₛ omega_l (wx : M.mem ω X) : Rd_entry_d ω ω j := by
  obtain_dep ⟨o,ho,finite⟩ := KPi.exists_omega_l (ZF.models_kpi_l Z)
  obtain rfl := ho.eq_l Z.1 hw
  obtain_dep ⟨v,_,ov⟩ := m.graph.2.1 o wx
  have tr := m.delta (n := 1) (φ := omega0_m .newest) (omega0_delta_l _)
    (by simp -implicitDefEqProofs) ⟨fun _ => o,fun _ => o⟩ ⟨fun _ => v,fun _ => v⟩ (fun _ => ov)
  simp only [omega0_sat_l Z.1] at tr
  have hv := tr.mp ⟨ho.1,fun i hi => (finite i).mp hi⟩
  have eq := Z.1.eq_of_same_members v o fun n =>
    ⟨fun hn => KPi.n0_in_inductive_l (ZF.models_kpi_l Z) ho.1 (hv.2 n hn),ho.2 v hv.1 n⟩
  exact eq ▸ ov

end Dj_bounded_map_d

end YesMetaZFC.SetTheory.InnerModel
