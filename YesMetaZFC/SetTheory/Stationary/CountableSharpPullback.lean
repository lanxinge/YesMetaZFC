import YesMetaZFC.SetTheory.Stationary.CountableSharpMeasuredTrees
import YesMetaZFC.SetTheory.LargeCardinal.Demand.PrefixPullbackMeasures

/-! # 任意相对可构造实数集的同池正负树 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Relative Descriptive LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 先固定实数 sharp 的同一对测度树和测度池，再对任意相对可构造实数集
    仅用其有限前缀图拉回。两侧都给出通常树投影及完整测度塔判据。 -/
theorem cr_lr_measured_trees_l {ω η o κ δ ζ m β : M.Domain}
    (hw : M.IsOmega ω) (seq : Wd_sequence_d I ω η) (empty : ∀ x, ¬ M.mem x o)
    (row : Rd_entry_d o κ η) (under : ∀ i a, Rd_entry_d i a η → M.mem a m)
    (meas : Measurable_d I m) (acc : Acc M.mem m)
    (δκ : M.mem δ κ) (wd : Woodin_d I δ) (ζδ : M.mem ζ δ) (wdζ : Woodin_d I ζ)
    (wβ : M.mem ω β) (βζ : M.mem β ζ) :
    ∃ A K P τ χ H Y F L T S U, Baire_d I ω A ∧ Tc_d A K ∧
      M.IsPowerSetOf P ω ∧ M.IsCardinalOf I τ P ∧ M.IsHartogsNumber I χ τ ∧
      M.IsCartesianProduct I Y ω H ∧ Fseq_space_d I ω Y F ∧ Fseq_space_d I ω ω L ∧
      Tree_d F T ∧ Tree_d F S ∧ M.CardinalLessOrEqual I U ω ∧
      (∀ V, M.mem V U → ∃ n X, M.mem n ω ∧ M.IsFunctionSpace I X n H ∧
        FilterZF.Maximal_d (ℳ := M) X V ∧ Ed_complete_d χ X V) ∧
      (∀ V, M.mem V U → ∃ n X, M.mem n ω ∧ M.IsFunctionSpace I X n H ∧
        FilterZF.Maximal_d (ℳ := M) X V ∧ Ed_complete_d β X V) ∧
      ∀ B, M.MemberSubset B A → La_d K B →
        ∃ g T' S', Pf_map_d I ω L g ∧ Tree_d F T' ∧ Tree_d F S' ∧
          Tp_prefix_pull_d ω H Y F g T T' ∧ Tp_prefix_pull_d ω H Y F g S S' ∧
          ∀ x, Fn0_d ω ω x →
            (Tp_projection_d I ω ω Y F T' x ↔ M.mem x B) ∧
            (Tp_projection_d I ω ω Y F S' x ↔ ¬ M.mem x B) ∧
            (Td_measured_projection_d ω H Y T' U x ↔ M.mem x B) ∧
            (Td_measured_projection_d ω H Y S' U x ↔ ¬ M.mem x B) := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨A,_,_,P,τ,χ,H,Y,F,T,S,U,ba,_,power,card,hart,pair,space,tree,tree',count,pool,high,
    ⟨K,tc,query⟩,exactness⟩ := cr_sharp_measured_trees_l CM hw seq empty row under meas acc δκ wd ζδ wdζ wβ βζ
  obtain_dep ⟨L,real⟩ := ZF.fseq_space_exists_l I Z hw ω
  refine_pack ⟨A,K,P,τ,χ,H,Y,F,L,T,S,U,ba,tc,power,card,hart,pair,space,real,tree,tree',count,pool,high,?_⟩
  intro B sub con
  obtain_dep ⟨f,fn,lip,read⟩ := query B sub con
  obtain_dep ⟨g,r,ev⟩ := pf_map_exists_l Z ba real fn lip
  obtain_dep ⟨T',tr,pull⟩ := tp_prefix_pull_l Z r real space tree
  obtain_dep ⟨S',sr,pull'⟩ := tp_prefix_pull_l Z r real space tree'
  refine_pack ⟨g,T',S',r,tr,sr,pull,pull',fun x fx => ?_⟩
  have xA := (ba.2 x).mpr (fn0_function_l kp fx)
  obtain_dep ⟨y,yA,xy⟩ := fn.2.2 x xA
  have fy := fn0_of_function_l kp ((ba.2 y).mp yA)
  have xy₀ := ev x y xy
  obtain_dep ⟨pos,neg,pt,ps⟩ := exactness y fy
  have a := pos.trans (read x y xy)
  have b := neg.trans (not_congr (read x y xy))
  exact ⟨(pull.projection_l Z r hw real space pair fx fy xy₀).trans a,
    (pull'.projection_l Z r hw real space pair fx fy xy₀).trans b,
    (pull.measured_l Z r hw real space pair fx fy xy₀).trans (pt.symm.trans a),
    (pull'.measured_l Z r hw real space pair fx fy xy₀).trans (ps.symm.trans b)⟩

end YesMetaZFC.SetTheory.Stationary
