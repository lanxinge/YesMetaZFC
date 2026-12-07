import YesMetaZFC.SetTheory.Stationary.CountableSharpComplement
import YesMetaZFC.SetTheory.LargeCardinal.Demand.PrefixPullbackImage
import YesMetaZFC.SetTheory.LargeCardinal.Demand.PrefixPullbackMeasures
import YesMetaZFC.SetTheory.Card.PowerBound

/-! # 相对可构造实数集的地面拉回树在小强迫后仍互补 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Relative Descriptive LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 给定偏序大小界 ν，在地面先固定实际拉回及其序数互补树。
    对全部大小至多 ν 的偏序统一产生名字预算，新输入沿同一张地面有限表求值。 -/
theorem cr_lr_bounded_trees_l {ω η o κ δ ζ m ν : M.Domain}
    (hw : M.IsOmega ω) (seq : Wd_sequence_d I ω η) (empty : ∀ x, ¬ M.mem x o)
    (row : Rd_entry_d o κ η) (under : ∀ i a, Rd_entry_d i a η → M.mem a m)
    (meas : Measurable_d I m) (acc : Acc M.mem m)
    (δκ : M.mem δ κ) (wd : Woodin_d I δ) (ζδ : M.mem ζ δ) (wdζ : Woodin_d I ζ)
    (νζ : M.mem ν ζ) :
    ∃ A K P τ χ H Y F Λ Y' F' L T C,
      Baire_d I ω A ∧ Tc_d A K ∧ M.IsPowerSetOf P ω ∧ M.IsCardinalOf I τ P ∧
      M.IsOrdinal χ ∧ M.mem ω χ ∧ M.mem τ χ ∧ M.mem ν χ ∧
      M.IsCartesianProduct I Y ω H ∧ Fseq_space_d I ω Y F ∧ Tree_d F T ∧
      M.IsCartesianProduct I Y' ω Λ ∧ Fseq_space_d I ω Y' F' ∧ Tree_d F' C ∧ Fseq_space_d I ω ω L ∧
      ∀ B, M.MemberSubset B A → La_d K B →
        ∃ g T₀ C₀, Pf_map_d I ω L g ∧ Tree_d F T₀ ∧ Tree_d F' C₀ ∧
          Tp_prefix_pull_d ω H Y F g T T₀ ∧ Tp_prefix_pull_d ω Λ Y' F' g C C₀ ∧
          (∀ x, Fn0_d ω ω x → (Tp_projection_d I ω ω Y F T₀ x ↔ M.mem x B) ∧
            (Tp_projection_d I ω ω Y' F' C₀ x ↔ ¬ M.mem x B)) ∧
          ∀ Q R, M.CardinalLessOrEqual I Q ν →
            ∀ (ord : Cond_order_d M Q R Q) (G : M.Domain → Prop) (gen : Generic_d M Q R Q G),
              let E := extension_l M Z Q R Q G
              let ZE := preserves_zf_l ord Z gen
              let J := kp_pair_l (ZF.modelsKP ZE)
              ∃ (e : M.Domain → E.Domain) (b : M.Domain) (U : E.Domain),
                G b ∧ Function.Injective e ∧
                (∀ a x, E.mem x (e a) ↔ ∃ c, M.mem c a ∧ e c = x) ∧
                (∀ a t, Check_d M b a t → Qval_d M Q R Q G t (e a)) ∧
                Rq_complete_pool_d (e ω) (e H) (e χ) U ∧
                ∀ x, Fn0_d (e ω) (e ω) x → ∃ y, Fn0_d (e ω) (e ω) y ∧ Pf_eval_d (e g) x y ∧
                  (∀ v, Fn0_d (e ω) (e ω) v → Pf_eval_d (e g) x v → v = y) ∧
                  (Tp_projection_d J (e ω) (e ω) (e Y) (e F) (e T₀) x ↔
                    Tp_projection_d J (e ω) (e ω) (e Y) (e F) (e T) y) ∧
                  (Tp_projection_d J (e ω) (e ω) (e Y') (e F') (e C₀) x ↔
                    Tp_projection_d J (e ω) (e ω) (e Y') (e F') (e C) y) ∧
                  (Tp_projection_d J (e ω) (e ω) (e Y) (e F) (e T₀) x ↔
                    Td_measured_projection_d (e ω) (e H) (e Y) (e T₀) U x) ∧
                  (Tp_projection_d J (e ω) (e ω) (e Y') (e F') (e C₀) x ↔
                    ¬ Tp_projection_d J (e ω) (e ω) (e Y) (e F) (e T₀) x) := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨β,νβ,βζ,wβ,regβ,strongβ⟩ := woodin_inaccessible_above_l I CM hw wdζ νζ
  obtain_dep ⟨κ₀,κβ,inf,wκ,νκ⟩ := ZF.common_cardinal_l I Z regβ.isCardinal.1 wβ wβ νβ
  obtain_dep ⟨A,_,_,P,τ,χ,H,Y,F,T,Λ,Y',F',C,ba,_,⟨K,tc,reduce⟩,pow,card,oχ,wχ,τχ,hβ,
    pair,space,tree,pair',space',tree',truth,lift⟩ :=
      cr_sharp_bounded_trees_l CM hw seq empty row under meas acc δκ wd ζδ wdζ wβ βζ
  obtain_dep ⟨L,real⟩ := ZF.fseq_space_exists_l I Z hw ω
  refine_pack ⟨A,K,P,τ,χ,H,Y,F,Λ,Y',F',L,T,C,ba,tc,pow,card,oχ,wχ,τχ,hβ ν νβ,pair,space,tree,pair',space',tree',real,?_⟩
  intro B sub con
  obtain_dep ⟨f,fn,lip,code⟩ := reduce B sub con
  obtain_dep ⟨g,map,evaluate⟩ := pf_map_exists_l Z ba real fn lip
  obtain_dep ⟨T₀,t₀,pull⟩ := tp_prefix_pull_l Z map real space tree
  obtain_dep ⟨C₀,c₀,pull'⟩ := tp_prefix_pull_l Z map real space' tree'
  refine_pack ⟨g,T₀,C₀,map,t₀,c₀,pull,pull',fun x fx => ?_,?_⟩
  · obtain_dep ⟨y,yA,xy⟩ := fn.2.2 x ((ba.2 x).mpr (fn0_function_l kp fx))
    have fy := fn0_of_function_l kp ((ba.2 y).mp yA)
    have ev := evaluate x y xy
    obtain_dep ⟨pos,neg⟩ := truth y fy
    exact ⟨(pull.projection_l Z map hw real space pair fx fy ev).trans (pos.trans (code x y xy)),
      (pull'.projection_l Z map hw real space' pair' fx fy ev).trans (neg.trans (not_congr (code x y xy)))⟩
  · intro Q R qν ord G gen
    obtain_dep ⟨f,fq⟩ := qν
    obtain ⟨i,iν⟩ := νκ
    obtain_dep ⟨S,prod⟩ := ZF.exists_cartesianProduct Z I ω Q
    obtain_dep ⟨W,power⟩ := ZF.exists_powerSet Z S
    have sκ := ZF.infinite_product_l I Z hw inf wκ (ZF.exists_compositionInjection Z I fq iν) prod
    obtain_dep ⟨μ,μβ,size⟩ := ZF.strong_power_bound_l I Z strongβ κβ sκ power
    let E := extension_l M Z Q R Q G
    let ZE := preserves_zf_l ord Z gen
    let K := ZF.modelsKP ZE
    obtain_dep ⟨e,b,U,hb,ei,ef,checks,pool,agree⟩ := lift Q R S W μ prod power (hβ μ μβ) size ord G gen
    have wE := image_omega_l (hEN := ZE.1) e ei ef Z (internal_foundation_l ord Z gen) hw
      (fun x => KP.difference_exists_d K x (e ω))
    have mapE := pf_map_image_l Z ZE e ei ef map
    have realE := image_fseq_l Z ZE e ei ef hw wE real
    have spaceE := image_fseq_l Z ZE e ei ef hw wE space
    have spaceE' := image_fseq_l Z ZE e ei ef hw wE space'
    have pairE := image_product_l (hEN := ZE.1) (hPN := KP.exists_pair K) e ei ef pair
    have pairE' := image_product_l (hEN := ZE.1) (hPN := KP.exists_pair K) e ei ef pair'
    have pullE := pull.image_l Z ZE e ei ef hw wE map space
    have pullE' := pull'.image_l Z ZE e ei ef hw wE map space'
    refine_pack ⟨e,b,U,hb,ei,ef,checks,pool,fun x fx => ?_⟩
    obtain_dep ⟨y,fy,ev⟩ := mapE.eval_exists_l ZE wE realE fx
    have posE := pullE.projection_l ZE mapE wE realE spaceE pairE fx fy ev
    have negE := pullE'.projection_l ZE mapE wE realE spaceE' pairE' fx fy ev
    have measureE := pullE.measured_l ZE mapE wE realE spaceE pairE fx fy ev (U := U)
    obtain_dep ⟨measured,neg⟩ := agree y fy
    exact_pack ⟨y,fy,ev,fun _ fv value => mapE.eval_unique_l ZE wE realE fx fv fy value ev,
      posE,negE,posE.trans (measured.trans measureE.symm),negE.trans (neg.trans (not_congr posE.symm))⟩

end YesMetaZFC.SetTheory.Stationary
