import YesMetaZFC.SetTheory.Stationary.CountableSharpMeasuredTrees
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureForcingComplement

/-! # 实数 sharp 的原测度表示及其地面序数互补树 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 用原 R1b 的实际可数测度池，把实数 sharp 的正树接到 R2 的地面序数互补树。
    取指定界和地面连续统后继中的较大者，两种完备性来自同一张测度表。 -/
theorem cr_sharp_complement_l {ω η o κ δ ζ m β : M.Domain}
    (hw : M.IsOmega ω) (seq : Wd_sequence_d I ω η) (empty : ∀ x, ¬ M.mem x o)
    (row : Rd_entry_d o κ η) (under : ∀ i a, Rd_entry_d i a η → M.mem a m)
    (meas : Measurable_d I m) (acc : Acc M.mem m)
    (δκ : M.mem δ κ) (wd : Woodin_d I δ) (ζδ : M.mem ζ δ) (wdζ : Woodin_d I ζ)
    (wβ : M.mem ω β) (βζ : M.mem β ζ) :
    ∃ A α D P τ χ H Y F T U_t L e θ C J Λ Y' F' R,
      Baire_d I ω A ∧ Cr_sharp_club_d Z ω A α D ∧ Cr_lr_reduction_d I ω A D ∧
      M.IsPowerSetOf P ω ∧ M.IsCardinalOf I τ P ∧
      M.IsOrdinal χ ∧ M.mem ω χ ∧ M.mem τ χ ∧ M.MemberSubset β χ ∧
      M.IsCartesianProduct I Y ω H ∧ Fseq_space_d I ω Y F ∧ Tree_d F T ∧
      M.CardinalLessOrEqual I U_t ω ∧ Rq_complete_pool_d ω H χ U_t ∧
      Fseq_space_d I ω U_t L ∧ M.IsSetInjectionFromTo I e L ω ∧
      Rq_complement_budget_d Z ω H U_t χ θ Λ J ∧ Rq_pool_quotients_d Z ω H θ U_t C J ∧ M.IsOrdinal Λ ∧
      M.IsCartesianProduct I Y' ω Λ ∧ Fseq_space_d I ω Y' F' ∧ Tree_d F' R ∧
      (∀ b, M.mem b R ↔ M.mem b F' ∧ Rq_complement_node_d ω H Y T U_t e θ J Λ b) ∧
      ∀ x, Fn0_d ω ω x →
        (Tp_projection_d I ω ω Y F T x ↔ ∃ y, Rc_read_d I ω x y ∧ M.mem y D) ∧
        (Tp_projection_d I ω ω Y' F' R x ↔ ¬ ∃ y, Rc_read_d I ω x y ∧ M.mem y D) ∧
        (Tp_projection_d I ω ω Y F T x ↔ Td_measured_projection_d ω H Y T U_t x) := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨A,α,D,P,τ,χ₀,H,Y,F,T,S,U_t,ba,sharp,power,card,bound,pair,words,tree,_,small,measure,high,reduce,truth⟩ :=
    cr_sharp_measured_trees_l CM hw seq empty row under meas acc δκ wd ζδ wdζ wβ βζ
  obtain_dep ⟨j,sing⟩ := ZF.exists_singletonInjectionToPowerSet Z I power
  obtain_dep ⟨i,bi⟩ := card.2
  obtain_dep ⟨k,ki,_⟩ := ZF.exists_inverseBijectionWithPairs Z I bi
  have pτ : M.CardinalLessOrEqual I P τ := ⟨k,ki.1⟩
  have τχ := (bound.2 τ card.1.1).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
  have wχ := (bound.2 ω (hw.isOrdinal (ZF.modelsKP Z))).mpr (ZF.exists_compositionInjection Z I sing ki.1)
  have base : Rq_complete_pool_d ω H χ₀ U_t := fun U u_t => by
    obtain_dep ⟨n,X,nw,xx,u,c⟩ := measure U u_t
    exact_pack ⟨n,X,nw,(rq_words_l Z).mpr xx,u,c⟩
  have up : Rq_complete_pool_d ω H β U_t := fun U u_t => by
    obtain_dep ⟨n,X,nw,xx,u,c⟩ := high U u_t
    exact_pack ⟨n,X,nw,(rq_words_l Z).mpr xx,u,c⟩
  obtain_dep ⟨_,_,_,_,bζ,_,_,_⟩ := wdζ
  have oβ := bζ.isCardinal.1.mem βζ
  obtain_dep ⟨χ,oχ,hω,hτ,sub,pool⟩ : ∃ χ, M.IsOrdinal χ ∧ M.mem ω χ ∧ M.mem τ χ ∧
      M.MemberSubset β χ ∧ Rq_complete_pool_d ω H χ U_t := by
    rcases oβ.trichotomy Z.1 bound.1 (KP.difference_exists_d kp) (KP.intersection_exists_d kp β χ₀) with eq | lt | gt
    · exact_pack ⟨χ₀,bound.1,wχ,τχ,(Z.1.eq_of_same_members β χ₀ eq).symm ▸ fun _ h => h,base⟩
    · exact_pack ⟨χ₀,bound.1,wχ,τχ,bound.1.transitive.memberSubset lt,base⟩
    · exact_pack ⟨β,oβ,wβ,oβ.transitive χ₀ gt τ τχ,fun _ h => h,up⟩
  obtain_dep ⟨L,e,θ,C,J,Λ,Y',F',ls,ei,oθ,chart,oΛ,pair',words',complements⟩ :=
    rq_measured_complements_l Z CM hw small power pτ oχ hτ hω pool
  obtain_dep ⟨R,tree',nodes,proj⟩ := complements Y T
  refine_pack ⟨A,α,D,P,τ,χ,H,Y,F,T,U_t,L,e,θ,C,J,Λ,Y',F',R,ba,sharp,reduce,power,card,oχ,hω,hτ,sub,pair,words,tree,small,pool,
    ls,ei,oθ,chart,oΛ,pair',words',tree',nodes,fun x fx => ?_⟩
  obtain_dep ⟨pos,_,measured,_⟩ := truth x fx
  exact ⟨pos,(proj x fx).trans (not_congr (measured.symm.trans pos)),measured⟩

/-- R2 的实数 sharp 实例。先在地面同时固定两棵树，随后对每个满足名字预算的
    实际力迫扩张取得这两棵原树的投影互补和提升测度表示。 -/
theorem cr_sharp_bounded_trees_l {ω η o κ δ ζ m β : M.Domain}
    (hw : M.IsOmega ω) (seq : Wd_sequence_d I ω η) (empty : ∀ x, ¬ M.mem x o)
    (row : Rd_entry_d o κ η) (under : ∀ i a, Rd_entry_d i a η → M.mem a m)
    (meas : Measurable_d I m) (acc : Acc M.mem m)
    (δκ : M.mem δ κ) (wd : Woodin_d I δ) (ζδ : M.mem ζ δ) (wdζ : Woodin_d I ζ)
    (wβ : M.mem ω β) (βζ : M.mem β ζ) :
    ∃ A α D P τ χ H Y F T Λ Y' F' C,
      Baire_d I ω A ∧ Cr_sharp_club_d Z ω A α D ∧ Cr_lr_reduction_d I ω A D ∧
      M.IsPowerSetOf P ω ∧ M.IsCardinalOf I τ P ∧
      M.IsOrdinal χ ∧ M.mem ω χ ∧ M.mem τ χ ∧ M.MemberSubset β χ ∧
      M.IsCartesianProduct I Y ω H ∧ Fseq_space_d I ω Y F ∧ Tree_d F T ∧
      M.IsCartesianProduct I Y' ω Λ ∧ Fseq_space_d I ω Y' F' ∧ Tree_d F' C ∧
      (∀ x, Fn0_d ω ω x →
        (Tp_projection_d I ω ω Y F T x ↔ ∃ r, Rc_read_d I ω x r ∧ M.mem r D) ∧
        (Tp_projection_d I ω ω Y' F' C x ↔ ¬ ∃ r, Rc_read_d I ω x r ∧ M.mem r D)) ∧
      ∀ B R S W μ, M.IsCartesianProduct I S ω B → M.IsPowerSetOf W S →
        M.mem μ χ → M.CardinalLessOrEqual I W μ →
        ∀ (ord : Cond_order_d M B R B) (G : M.Domain → Prop) (gen : Generic_d M B R B G),
          let E := extension_l M Z B R B G
          let ZE := preserves_zf_l ord Z gen
          let J := kp_pair_l (ZF.modelsKP ZE)
          ∃ (e : M.Domain → E.Domain) (b : M.Domain) (U : E.Domain),
            G b ∧ Function.Injective e ∧
            (∀ a x, E.mem x (e a) ↔ ∃ c, M.mem c a ∧ e c = x) ∧
            (∀ a t, Check_d M b a t → Qval_d M B R B G t (e a)) ∧
            Rq_complete_pool_d (e ω) (e H) (e χ) U ∧
            ∀ x, Fn0_d (e ω) (e ω) x →
              (Tp_projection_d J (e ω) (e ω) (e Y) (e F) (e T) x ↔
                Td_measured_projection_d (e ω) (e H) (e Y) (e T) U x) ∧
              (Tp_projection_d J (e ω) (e ω) (e Y') (e F') (e C) x ↔
                ¬ Tp_projection_d J (e ω) (e ω) (e Y) (e F) (e T) x) := by
  obtain_dep ⟨A,α,D,P,τ,χ,H,Y,F,T,U,L,i,θ,S,J,Λ,Y',F',C,ba,sh,reduce,pow,card,oχ,wχ,τχ,sub,
    pair,words,tree,small,pool,seqs,index,budget,chart,_,pair',words',tree',nodes,truth⟩ :=
    cr_sharp_complement_l CM hw seq empty row under meas acc δκ wd ζδ wdζ wβ βζ
  refine_pack ⟨A,α,D,P,τ,χ,H,Y,F,T,Λ,Y',F',C,ba,sh,reduce,pow,card,oχ,wχ,τχ,sub,pair,words,tree,pair',words',tree',
    fun x fx => ⟨(truth x fx).1,(truth x fx).2.1⟩,?_⟩
  intro B R S W μ prod power hμ bound ord G gen
  obtain_dep ⟨b,hb⟩ := gen.inhabited
  obtain_dep ⟨e,checks,full,inj⟩ := check_map_l ord Z gen hb
  obtain_dep ⟨U',lift,_,exact'⟩ := rq_forcing_complements_l CM ord gen hb inj full checks hw oχ wχ hμ
    prod power bound seqs index small pool chart budget pair' words'
  exact_pack ⟨e,b,U',hb,inj,full,checks,lift,exact' pair words tree nodes (fun x fx => (truth x fx).2.2)⟩

end YesMetaZFC.SetTheory.Stationary
