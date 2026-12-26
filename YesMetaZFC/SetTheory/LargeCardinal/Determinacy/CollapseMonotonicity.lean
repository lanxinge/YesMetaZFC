import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.Stabilization
import YesMetaZFC.Model.Forcing.Collapse.ProductRankAbsorption
open scoped YesMetaZFC.Tactic.Slim

/-! # 单个大坍缩检验蕴含每个较小坍缩检验

从指定的小泛型出发，再做一次大坍缩。已有的积吸收给出大坍缩扩张，
小扩张成员满地映入其中。大扩张内的覆盖沿实数截面秩反射回小扩张。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private theoremₛ tc_down_countable_l (s : Nat → M.Domain) (onto : Function.Surjective s)
    {ω κ α X} (hw : M.IsOmega ω) (card : M.IsUncountableCardinal I ω κ)
    (bound : M.MemberSubset α κ) (h : Tc_stage_d I ω κ X) : Tc_stage_d I ω α X := by
  obtain ⟨Γ,Y,F,T,S,trees,yes,no,test⟩ := h
  obtain ⟨Q,R,small,order,O⟩ := td_collapse_order_l CM (δ := α) hw
  refine ⟨Γ,Y,F,T,S,trees,yes,no,tc_force_generic_l CM s onto small order ?_⟩
  intro H gen j ji jf ground
  let E := extension_l M Z Q R Q H
  have ze := preserves_zf_l O Z gen
  have ke := ZF.modelsKP ze
  obtain ⟨o,empty,ow⟩ := hw.1.1
  have oq := (small o).mpr ⟨o,ow,ds_empty_fun_l I empty⟩
  have top q (hq : M.mem q Q) := (order q o).mpr ⟨hq,oq,fun v hv => (empty v hv).elim⟩
  obtain ⟨a,ha⟩ := gen.inhabited
  have hit := gen.upward a o ha oq (top _ (gen.proper _ ha).1)
  obtain ⟨l,checks,_,_⟩ := check_map_l O Z gen hit
  have eq : l = j := funext fun x => (gval_check_map_l O Z gen hit l checks x _).mp (ground x)
  subst l
  obtain ⟨P,U,big,ord,L⟩ := td_collapse_order_l CM (δ := κ) hw
  have old := image_cond_order_l (ZF.modelsKP Z) ze.1 j ji jf L
  obtain ⟨t,all⟩ := extension_countable_l Z (B := Q) (R := R) (z := Q) (G := H) s onto
  have positive := (image_member_l j ji jf).mpr ((big _).mpr ⟨o,ow,ds_empty_fun_l I empty⟩)
  obtain ⟨K,more,_⟩ := internal_generic_l old t all positive
    (fun eq => KP.mem_irrefl_d ke (j P) (eq ▸ positive))
  obtain ⟨G,g,_,e,ei,ef,eg,_⟩ := fseq_pair_real_l CM (V := M) O L hw card small bound big ord
    top gen hit j checks (fun _ _ _ _ => Iff.rfl) old more
  let N := extension_l M Z P U P G
  let zn := preserves_zf_l L Z g
  let kn := ZF.modelsKP zn
  have ew := image_omega_kp_l j ji jf Z ke hw
  have nw := image_omega_kp_l e ei ef ze kn ew
  have pair := image_product_l (hEN := ze.1) (hPN := KP.exists_pair ke) j ji jf trees.letters
  have words := image_fseq_l Z ze j ji jf hw ew trees.sequences
  have dc := ZFC.dc_l (kp_pair_l ke) (preserves_zfc_l O CM gen) ew
  have cover := test.generic_l CM big ord L g (e ∘ j) eg
  intro x fx
  have down {T} (tr : Tree_d F T) := tp_projection_reflect_l ze zn e ei ef ew nw dc pair words
    (image_tree_l j ji jf tr) fx
  exact (cover (e x) (image_function_l (hEN := zn.1) (hPN := KP.exists_pair kn) e ei ef fx)).imp
    (down trees.pos) (down trees.neg)

attribute [local simp] Formula.isUncountableCardinal

variable (J : kpair_convention_l.Interpretation M) in
private set_predicate Tc_down_d / tc_down_m (ω κ α X) in M using J :=
  ⟪Formula.satisfies_isOmega_iff(ω) ∧ Formula.satisfies_isUncountableCardinal_iff(ω,κ) ∧
    α ⊆ κ ∧ tc_stage_sat_l(ω,κ,X)⟫

theoremₛ Tc_stage_d.down_l {ω κ α X} (hw : M.IsOmega ω)
    (card : M.IsUncountableCardinal I ω κ) (bound : M.MemberSubset α κ)
    (h : Tc_stage_d I ω κ X) : Tc_stage_d I ω α X := by
  let φ := tc_down_m (.bound (0 : Fin 4)) (.bound 1) (.bound 2) (.bound 3)
  let ψ := tc_stage_m (.bound (0 : Fin 4)) (.bound 2) (.bound 3)
  let ρ : Env M 4 := ⟨[ω,κ,α,X].get,fun _ => ω⟩
  have valid (N : Structure.{u}) (z : N.Models ZFC) (s : Nat → N.Domain) (onto : Function.Surjective s)
      (η : Env N 4) (hyp : Formula.satisfies η φ) : Formula.satisfies η ψ := by
    let J := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))
    obtain ⟨w,c,b,t⟩ := (tc_down_sat_l J z.1 η ..).mp hyp
    exact (tc_stage_sat_l J z.1 η ..).mpr (tc_down_countable_l z s onto w c b t)
  have raw : Formula.satisfies ρ φ := (tc_down_sat_l I Z.1 ρ ..).mpr ⟨hw,card,bound,h⟩
  exact (tc_stage_sat_l I Z.1 ρ ..).mp (FirstOrderSemantics.countable_consequence_l φ ψ
    (tc_down_m_freeClosed _ _ _ _ rfl rfl rfl rfl) (tc_stage_m_freeClosed _ _ _ rfl rfl rfl) valid CM ρ raw)

/-- 固定递增的 Woodin 列后，存在一个与实数集无关的内部下标。
从该项起，一个坐标的检验就等价于整列检验。本结论无需上方可测基数。 -/
theoremₛ wd_tc_eventual_l {ω η B} (seq : Wd_sequence_d I ω η) (base : Baire_d I ω B) :
    ∃ m, M.mem m ω ∧ ∀ i δ, Rd_entry_d i δ η → M.MemberSubset m i →
      ∀ A, M.MemberSubset A B → (Tc_stage_d I ω δ A ↔ Tc_each_d I ω η B A) := by
  have hw := base.1
  let k := ZF.modelsKP Z
  have ow := hw.isOrdinal k
  obtain ⟨o,empty,oω⟩ := hw.1.1
  obtain ⟨κ,ok⟩ := (seq.domain o).mp oω
  obtain ⟨m,α,ma,stable⟩ := tc_stable_l CM base (seq.woodin _ _ ok) ok
  have mw := (seq.domain _).mpr ⟨_,ma⟩
  refine ⟨m,mw,fun i δ id₀ mi A sub => ⟨?_,fun h => h.2 _ _ id₀⟩⟩
  intro test
  have iw := (seq.domain _).mpr ⟨_,id₀⟩
  obtain ⟨w,_,hw',wd,reg,_⟩ := seq.woodin i δ id₀
  have card : M.IsUncountableCardinal I ω δ := ⟨reg.isCardinal,hw'.eq_l Z.1 hw ▸ wd⟩
  have earlier {j γ} (row : Rd_entry_d j γ η) (ji : M.MemberSubset j i) : Tc_stage_d I ω γ A := by
    rcases ordinal_subset_cases_l k (ow.mem ((seq.domain _).mpr ⟨_,row⟩)) (ow.mem iw) ji with e | lt
    · subst j
      exact seq.function.2 _ _ _ id₀ row ▸ test
    · exact test.down_l CM hw card (reg.isCardinal.1.transitive.memberSubset (seq.increasing _ _ _ _ lt row id₀))
  exact stable A sub (earlier ok (fun x xo => (empty x xo).elim)) (earlier ma mi)

end YesMetaZFC.SetTheory.LargeCardinal
