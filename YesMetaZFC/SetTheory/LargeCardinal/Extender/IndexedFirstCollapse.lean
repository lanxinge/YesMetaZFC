import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedApproachability
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ActiveSuccessor
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSuccessorTest
import YesMetaZFC.SetTheory.LargeCardinal.Extender.NaturalLengthClub
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstProjectum

/-! # 第三型行与首次坍缩的两种高度

设接行以前 κ 的子集都已在旧层中，接行后出现了新的 κ 子集。
若自然长度低于旧高度，出现高度直接给出短 club。
否则同一新集合在压扁层和原载体上各有一份内部定义。
两份结构分别用同一个小子集取首个纯理论缺失级，并各自得到低表和名字的结论。
原载体还给出原生 Σ₁ 投射和低参数的共同界，并另取最早的测试等级，操作图、求值图和缺失截面均在接行后继中。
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
variable {α β η χ μ l m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}

variable {κ ν U W T : M.Domain}

variable (hw : M.IsOmega ω) (oy : M.IsOrdinal α) (ly : InnerModel.Ja_value_d A α Y)
    (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
    (cb : M.mem χ β) (card : Ra_card_d β Y) (small : Ra_local_size_d χ β Y)
    (emb : Ra_delta_map_d k X Y j) (fin : Ra_fin_map_d k X A Y A j)
    (crit : Wd_crit_d I X j d d') (span : Eg_hull_d ω X j d β Y)
    (dc : M.mem d χ) (high : Eg_cofinal_d ω X j d χ) (bound : Eg_bound_d ω X j d β χ)
include hw oy ly lx acc cb card small emb fin crit span dc high bound

variable (trace : Eg_trace_d ω d β X j F)
include trace

/-- 接行原谓词与原载体不需要外部标准的公式长度。 -/
theoremₛ Eg_hull_d.missing_l (db : M.mem d b) (bc : Ra_card_d b X) (size : Ra_local_size_d d b X)
    (act : Eg_active_d ω A X d b χ β F H) (app : Ra_append_d X H β P) (step : Ja_step_d P X T)
    (ok : M.IsOrdinal κ) (kc : M.MemberSubset κ χ) (dk : M.MemberSubset D κ) (dt : M.mem D T) (out : ¬ M.mem D X) :
    ∃ V W R e S, InnerModel.Ja_value_d A b V ∧ Ra_layer_d A χ W ∧ M.MemberSubset W X ∧
      Eg_piece_d ω χ F V R ∧ Spred_d I e W R S ∧ ¬ M.mem D W ∧ Ra_def_subset_d I ω e W κ D ∧
      (∀ ζ, M.mem ζ β → ∃ J, M.mem J T ∧ Eg_piece_d ω ζ F V J) ∧
      Ra_closed_d H X ∧ ∃ c G, Spred_d I c X H G ∧ Ra_def_subset_d I ω c X κ D := by
  obtain_dep ⟨ht,b',V,_,W,R,e,S,db',_,bc',size',lv,_,layer,piece,hs,H',c,G,act',amen,collect,full,_,move,_⟩ :=
    span.squash_l Z hw oy ly lx acc cb card small emb fin crit dc high bound trace
  have eq : b = b' := by
    rcases KP.ordinal_trichotomy_l k bc.2.1 bc'.2.1 with eq | lt | gt
    · exact eq
    · exact (bc.2.2 d db (size' b lt)).elim
    · exact (bc'.2.2 d db' (size b' gt)).elim
  subst b'
  obtain rfl := Z.1.eq_of_same_members H H' (fun p => (act p).trans (act' p).symm)
  have ob := card.2.1
  have big : Ra_layer_d A β X := ⟨β,ob,lx,ht⟩
  have wx := ja_value_trans_l K lx W (layer.mem_l Z big cb)
  have kx : M.mem κ X := by
    exact ((ht κ).mp (KP.ordinal_mem_transitive_of_subset_l k ok (ob.mem cb) kc ob.transitive cb)).1
  have cut := (act.def_iff_l Z ob lx ht app hw full step ((ja_step_spec_l K step).2.1 _ kx)
    (ja_value_trans_l K lx _ kx) dk).mp dt
  exact ⟨V,W,R,e,S,lv,layer,wx,piece,hs,fun h => out (wx D h),move κ D kc cut,
    collect P T app step,amen,c,G,full,cut⟩

omit lx in
/-- 旧高度在自然长度以内时，由真正的接行后继中的满射取对角集。
    只搬运对角集的定义，满射本身的输出可以超出压扁层。 -/
theoremₛ Eg_hull_d.first_collapse_l
    (ln : M.IsLimitOrdinal ν) (lu : InnerModel.Ja_value_d A ν U) (ht : Ra_height_d ν U)
    (kn : M.mem κ ν) (num : Ra_local_size_d κ ν U) (s : Ra_power_cut_d A ν U κ β X)
    (db : M.mem d b) (bc : Ra_card_d b X) (size : Ra_local_size_d d b X)
    (act : Eg_active_d ω A X d b χ β F H) (app : Ra_append_d X H β P)
    (step : Ja_step_d P X T) (ft : M.mem f T)
    (fn : M.IsSetFunctionFromTo I f κ ν) (onto : M.IsSetSurjectiveOnto I f κ ν) :
    (ν = β ∧ M.MemberSubset χ κ ∧ ∃ C, Ra_approach_d k κ ν U C) ∨
    (M.MemberSubset ν χ ∧ ∃ V W R e S D, InnerModel.Ja_value_d A b V ∧
      Ra_layer_d A χ W ∧ M.MemberSubset U W ∧ M.MemberSubset W X ∧
      Eg_piece_d ω χ F V R ∧ Spred_d I e W R S ∧
      M.mem D T ∧ M.MemberSubset D κ ∧ ¬ M.mem D X ∧ ¬ M.mem D W ∧ Ra_def_subset_d I ω e W κ D ∧
      (∃ m B ρ, Rth_first_d k ω e W R χ U ν κ m B ρ ∧
        (ν = χ → (∃ C, Ra_approach_d k κ ν U C) ∨
          (Num_d 0 m ∧ ∃ δ, M.mem δ ν ∧ ∀ γ, M.mem γ ν → M.MemberSubset δ γ →
            ∃ P, Eg_piece_d ω γ F V P ∧ M.mem P T ∧ ¬ M.mem P X))) ∧
      Ra_closed_d H X ∧ ∃ c J, Spred_d I c X H J ∧ Ra_def_subset_d I ω c X κ D ∧
      (∃ n G τ σ, Rth_first_d k ω c X H β U ν κ n G τ ∧ Ra_pr1_d k ω c X σ ∧
        M.MemberSubset σ X ∧ (Num_d 0 n ↔ M.MemberSubset σ κ) ∧ (M.MemberSubset σ κ ∨ M.MemberSubset ν σ) ∧
          ((∃ C, Ra_approach_d k κ ν U C) ∨ ∀ p, M.mem p X →
            Rnm_bounded_d k X H p U ν ∧ Rnm_small_d k ω c X p U ν ∧
            (Ra_r1_gen_d k ω c X σ p → M.mem ν σ))) ∧
      ∃ γ O n G Q E, M.IsOrdinal γ ∧ Ra_order_value_d P γ X O ∧
        Ra_degree_d k ω H X O ν U n G Q ∧ M.mem G T ∧ M.mem Q T ∧
        Ra_test_d X Q κ E ∧ M.mem E T ∧ ¬ M.mem E X) := by
  have ob := card.2.1
  have oc := ob.mem cb
  by_cases cn : M.mem χ ν
  · exact .inl (span.below_cut_l Z hw oy ly acc cb card small emb fin crit dc high bound trace ln lu ht kn num s cn)
  have nc : M.MemberSubset ν χ := by
    rcases KP.ordinal_trichotomy_l k ln.1 oc with eq | lt | gt
    · exact eq ▸ fun _ h => h
    · exact oc.transitive _ lt
    · exact (cn gt).elim
  have nb := KP.ordinal_mem_transitive_of_subset_l k ln.1 oc nc ob.transitive cb
  have hx := (span.squash_l Z hw oy ly s.level acc cb card small emb fin crit dc high bound trace).1
  have old := act.same_l Z ob s.level hx app
  have lp := act.level_l Z ob s.level hx app
  have ux := ja_value_mem_l K nb lu s.level
  have lu' := ja_value_congr_l K ln.1 lu (B := P)
    (fun x xu => old x (ja_value_trans_l K s.level _ ux x xu))
  obtain_dep ⟨t,ot,bt⟩ := KP.ordinal_successor_l k ob
  obtain_dep ⟨Y',lt⟩ := ja_value_exists_l K P t
  obtain rfl := ja_step_unique_l K step (ja_successor_l K ob bt lp lt)
  have xt := (ja_step_spec_l K step).2.1
  have sub := ja_value_trans_l K lp U ux
  have kx := sub κ ((ht κ).mp kn).1
  have kt := xt κ kx
  obtain_dep ⟨D,dt,dk,miss⟩ := ja_collapse_fresh_l Z hw ln.1 lu' ln ht ot lt (xt _ ux) kt ft fn onto
  have out : ¬ M.mem D X := fun dx => miss (s.old D dx dk)
  obtain_dep ⟨V,W,R,e,S,lv,layer,wx,piece,hs,dw,def',collect,amen,c,J,src,raw⟩ :=
    span.missing_l Z hw oy ly s.level acc cb card small emb fin crit dc high bound trace db bc size
      act app step (ln.1.mem kn) (fun i h => nc i (ln.1.transitive _ kn _ h)) dk dt out
  have oldLayer : Ra_layer_d A ν U := ⟨ν,ln.1,lu,ht⟩
  have outer : ¬ M.mem β X := fun bx => KP.mem_irrefl_d k β ((hx β).mpr ⟨bx,ob⟩)
  have hT := app.mem_l Z outer act.tags_l ob lp hx src.2.1 step
  have uw := oldLayer.mono_l Z hw layer nc
  have oldW : ∀ E, M.mem E W → M.MemberSubset E κ → M.mem E U := fun E ew => s.old E (wx E ew)
  have ⟨a,oa,lw,htw⟩ := layer
  have cw : M.MemberSubset χ W := fun i ic => ((htw i).mp ic).1
  obtain_dep ⟨m,B,ρ,first⟩ := def'.first_l Z hw ln lu ht kn num uw oldW oa lw oc cw nc hs dw
  obtain_dep ⟨n,G,τ,highX⟩ := raw.first_l Z hw ln lu ht kn num sub s.old ob s.level ob
    (fun i ib => ((hx i).mp ib).1) s.above src out
  obtain_dep ⟨σ,pr,info⟩ := s.sigma_l Z hw ln lu ht kn num src amen ob (s.above _ kn) highX.drop raw miss
  refine .inr ⟨nc,V,W,R,e,S,D,lv,layer,uw,wx,piece,hs,dt,dk,out,dw,def',
    ⟨m,B,ρ,first,?_⟩,amen,c,J,src,raw,⟨n,G,τ,σ,highX,pr,info⟩,
    ja_first_test_l Z hw ob lp step hT ln.1 lu kx kn num sub s.old amen src out raw⟩
  intro eq
  have wu := layer.mono_l Z hw oldLayer (fun _ h => eq.symm ▸ h)
  have same := Z.1.eq_of_same_members W U fun x => ⟨wu x,uw x⟩
  subst W χ
  rcases piece.club_or_absent_l Z hw ln lu ht kn num s hs first.drop with club | ⟨zero,δ,dn,late⟩
  · exact .inl club
  refine .inr ⟨zero,δ,dn,?_⟩
  intro γ gn dg
  obtain_dep ⟨L,lt,part⟩ := collect γ (ob.transitive _ cb _ gn)
  exact ⟨L,part,lt,late γ gn dg L part⟩

end YesMetaZFC.SetTheory.LargeCardinal
