import YesMetaZFC.Model.SetTheory.LevyReflection.SmallImage
import YesMetaZFC.Model.SetTheory.Embedding.FiniteSupport
import YesMetaZFC.Model.SetTheory.Embedding.PredicateChart

/-! # 反射一条公式后限制到任意带谓词的成员

只须反射真值表的存在性。各个成员的赋值域和真值表可以变动，
不必在取壳前逐个列入参数。公式码的传递容器逐点固定。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} {ω μ χ θ P L C T X Y A B j N V f c R d S J U H e g t x y : M.Domain}
variable {Φ : List Lr_formula}

variable (k : M.Models KP) in
set_predicate Lr_chart_d / lr_chart_m (ω L C X A) in M using k, k.1 :=
  ⟪∃ c R J T, Spred0_d(c,X,A,R) ∧ Sft_truth_d(ω,X,R,L,C,J,T)⟫

local_alias "chart" => (⟨5,lr_chart_m .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4),
  by simp -implicitDefEqProofs⟩ : Lr_formula)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (m : Lr_map_d k ω N j Φ) (read : chart ∈ Φ)
    (prod : M.IsCartesianProduct I P ω ω) (ops : M.IsCartesianProduct I L ω P)
    (codes : Scode_d I ω C) (tr : M.TransitiveSet H) (fix : ∀ x, M.mem x H → Rd_entry_d x x j)
    (wh : M.mem ω H) (lh : M.mem L H) (ch : M.mem C H)
    (xy : Rd_entry_d X Y j) (ab : Rd_entry_d A B j) (ne : ∃ y, M.mem y Y) (sub : M.MemberSubset B Y)
include hw m read codes fix wh lh ch xy ab ne sub

private theoremₛ Lr_map_d.chart_l :
    ∃ c R J T, M.mem c N ∧ M.mem R N ∧ M.mem J N ∧ M.mem T N ∧
      Spred0_d c X A R ∧ Sft_truth_d k ω X R L C J T := by
  obtain_dep ⟨d,S,dst⟩ := spred_exists_l I Z ne sub
  obtain_dep ⟨K,U,truth⟩ := sft_truth_exists_l Z hw Y S L codes
  let M₀ := rt_model_l N m.ne_l
  let l := (KPi.models_iff_l.mp m.native).1
  let w : M₀.Domain := ⟨ω,m.src_l (fix _ wh)⟩
  let u : M₀.Domain := ⟨L,m.src_l (fix _ lh)⟩
  let v : M₀.Domain := ⟨C,m.src_l (fix _ ch)⟩
  let b : M₀.Domain := ⟨X,m.src_l xy⟩
  let a : M₀.Domain := ⟨A,m.src_l ab⟩
  let ρ : Env M₀ 5 := ⟨fun i => [w,u,v,b,a].get i,fun _ => w⟩
  let η : Env M 5 := ⟨fun i => [ω,L,C,Y,B].get i,fun _ => ω⟩
  have eq := m.sat_l Z hw read ρ η (Fin.cases (fix _ wh) (Fin.cases (fix _ lh)
    (Fin.cases (fix _ ch) (Fin.cases xy (Fin.cases ab (fun i => i.elim0))))))
  have low : Lr_chart_d l w u v b a :=
    (lr_chart_sat_l l ρ .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mp
      (eq.mpr ((lr_chart_sat_l k η .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mpr
        ⟨d,S,K,U,(spred0_iff_l k).mpr dst,truth⟩))
  obtain_dep ⟨c,R,J,T,src,tbl⟩ := low
  let ξ : Env M₀ 9 := ⟨fun i => [T,J,R,c,w,u,v,b,a].get i,fun _ => w⟩
  let ξ' : Env M 9 := image_env_l (M := M₀) (N := M) Subtype.val ξ
  have hs := (rt_model_delta_l m.trans m.ne_l (φ := spred0_m (.bound 3) (.bound 7) (.bound 8) (.bound 2))
    (spred0_delta_l ..) ξ).mp ((spred0_sat_l l.1 ξ ..).mpr src)
  have ht := (rt_model_delta_l m.trans m.ne_l (φ := sft_truth_m (.bound 4) (.bound 7) (.bound 2)
    (.bound 5) (.bound 6) (.bound 1) .newest) (sft_truth_delta_l ..) ξ).mp ((sft_truth_sat_l l ξ ..).mpr tbl)
  exact ⟨c.val,R.val,J.val,T.val,c.property,R.property,J.property,T.property,
    (spred0_sat_l Z.1 ξ' (.bound 3) (.bound 7) (.bound 8) (.bound 2)).mp hs,
    (sft_truth_sat_l k ξ' (.bound 4) (.bound 7) (.bound 2) (.bound 5)
      (.bound 6) (.bound 1) .newest).mp ht⟩

include prod ops tr in
theoremₛ Lr_map_d.predicate_l : ∃ f, M.IsRestrictionOf I f j X ∧ Spred_emb_d I ω X A Y B f := by
  obtain_dep ⟨c,R,J,T,cn,rn,jn,tn,src,tbl⟩ :=
    m.chart_l Z hw read codes fix wh lh ch xy ab ne sub
  obtain_dep ⟨d,cd⟩ := m.value_l cn
  obtain_dep ⟨S,rs⟩ := m.value_l rn
  obtain_dep ⟨K,jk⟩ := m.value_l jn
  obtain_dep ⟨U,tu⟩ := m.value_l tn
  have delta {n} {φ : Formula 1 n} (dp : φ.IsDelta0) (cp : φ.FreeClosed) := m.delta_l Z hw φ cp dp
  have dst : Spred0_d d Y B S := by
    transferₛ from src via delta using [cd,xy,ab,rs,spred0_delta_l] reading spred0_sat_l
  have left := (spred0_iff_l k).mp src
  have right := (spred0_iff_l k).mp dst
  obtain_dep ⟨_,_,_,_,_,_,_,_,graph,_⟩ := m.graph
  obtain_dep ⟨f,res,full⟩ := sft_restriction_l Z delta hw graph.1 m.trans tr wh fix
    left.1 right.1 prod ops codes lh ch xy rs jk tu tbl
  exact ⟨f,res,c,R,d,S,left,right,full⟩

end YesMetaZFC.SetTheory
