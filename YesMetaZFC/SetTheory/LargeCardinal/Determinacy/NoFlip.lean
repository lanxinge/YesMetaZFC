import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.FilterFlip
open scoped YesMetaZFC.Tactic.Slim

/-! # 单次坍缩互补排除逐位翻转集

任一真实坍缩泛型给出一侧投影，截取决定该侧所用的可数稠密要求后
回到地面。原条件以下可选只在一位不同的两个地面读数，它们必在同一侧。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theoremₛ tc_no_flip_l (s : Nat → M.Domain) (onto : Function.Surjective s)
    {ω δ B o X} (base : Baire_d I ω B) (low : M.MemberSubset ω δ) (empty : ∀ i, ¬ M.mem i o)
    (set : Tc_stage_d I ω δ X)
    (flip : ∀ n x y, M.mem n ω → M.mem x B → M.mem y B → Mm_flip_d ω o n x y →
      (M.mem x X ↔ ¬ M.mem y X)) : False := by
  let k := ZF.modelsKP Z
  have hw := base.1
  obtain ⟨P,R,space,order,O⟩ := td_collapse_order_l CM (δ := δ) hw
  obtain ⟨z,hz,zw⟩ := hw.1.1
  have eq := Z.1.eq_of_same_members z o fun i => iff_of_false (hz i) (empty i)
  subst z
  obtain ⟨a,sa,aw⟩ := hw.1.2 o zw
  have ne : a ≠ o := fun e => empty _ (e ▸ sa.predecessor_mem)
  obtainₛ (point) f,fn,rule := ⟪i ∈ δ ↦ v ∈ ω |
    (i ∈ ω ∧ v = i) ∨ (i ∉ ω ∧ v = o)⟫ using I
  case value =>
    intro i _
    by_cases iw : M.mem i ω
    · exact ⟨i,iw,.inl ⟨iw,rfl⟩,fun v h => h.elim (fun e => e.2.symm) (fun h => (h.1 iw).elim)⟩
    · exact ⟨o,zw,.inr ⟨iw,rfl⟩,fun v h => h.elim (fun h => (iw h.1).elim) (fun e => e.2.symm)⟩
  have fh := fn0_of_function_l k fn
  obtain ⟨L,lab⟩ := mf_labels_l CM hw space fh
  have op := (space o).mpr ⟨o,zw,ds_empty_fun_l I empty⟩
  obtain ⟨G,gen,go⟩ := internal_generic_l O s onto op (fun e => KP.mem_irrefl_d k P (e ▸ op))
  obtain ⟨e,check,ef,ei⟩ := check_map_l O Z gen go
  have ground v := (gval_check_map_l O Z gen go e check v (e v)).mpr rfl
  let ZE := preserves_zf_l O Z gen
  obtain ⟨w,fw,sample⟩ := mf_samples_l CM hw space order fh lab ⟨o,low _ zw⟩ O gen e ei ef ground
  obtain ⟨Γ,Y,F,T,S,trees,pos,neg,forced⟩ := set
  have conflict {A : M.Domain} (side : ∃ b, M.mem b P ∧ Entry_d M b o R ∧ Ul_side_d ω A P R L b)
      (same : ∀ x y, M.mem x A → M.mem y A → (M.mem x X ↔ M.mem y X)) : False := by
    obtain ⟨b,hb,_,D,dense,safe⟩ := side
    obtain ⟨n,x,y,nw,fx,fy,sw,⟨H,hf,bh,hd,rx⟩,K,kf,bk,kd,ry⟩ :=
      mf_two_l CM hw space order fh lab hb dense (low _ zw) (low _ aw) ne
        ((rule _ _).mpr ⟨low _ zw,.inl ⟨zw,rfl⟩⟩) ((rule _ _).mpr ⟨low _ aw,.inl ⟨aw,rfl⟩⟩)
    have j := same x y (safe H hf bh hd x fx rx) (safe K kf bk kd y fy ry)
    have c := flip _ _ _ nw ((base.2 _).mpr (fn0_function_l k fx)) ((base.2 _).mpr (fn0_function_l k fy)) sw
    exact iff_not_self (j.symm.trans c)
  rcases forced.generic_l CM space order O gen e ground w (fn0_function_l (ZF.modelsKP ZE) fw) with t | u
  · exact conflict (tr_generic_side_l Z hw trees.letters trees.sequences trees.pos pos O gen go e ground sample t)
      (fun _ _ hx hy => iff_of_true hx hy)
  · obtainₛ A,law := ⟪v ∈ B | v ∉ X⟫
    have no v (h : Tp_projection_d I ω ω Y F S v) : M.mem v A :=
      (law _).mpr ⟨(base.2 _).mpr (h.elim fun _ b => b.2.2.1),neg v h⟩
    exact conflict (tr_generic_side_l Z hw trees.letters trees.sequences trees.neg no O gen go e ground sample u)
      (fun x y hx hy => iff_of_false ((law x).mp hx).2 ((law y).mp hy).2)

end YesMetaZFC.SetTheory.LargeCardinal
