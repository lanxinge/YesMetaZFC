import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalTruth
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProjectum
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSeparation
import YesMetaZFC.Tactic.Witness.Let

/-! # 带谓词的 Jensen 宏后继容纳原层上每个内部可定义子集

只把给定公式实际读取的坐标放进有限真值表。公式长度、参数列长度和
变量号都来自模型自己的 ω，既不要求它们外部标准，也不把全真值放进后继层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 用原结构的单个内部公式和任意内部有限参数，在指定的集合域上取截面。 -/
set_predicate Ra_def_subset_d / ra_def_subset_m (ω c X D U) in M using I :=
  ⟪∃ a n F r b s u i, Sformula_d(ω, a, n, F, r) ∧ b ∈ ω ∧
    Formula.satisfies_isFunctionFromTo_iff(s, b, X) ∧ u ∈ X ∧ i ∈ ω ∧
    ∀ x, x ∈ U ↔ x ∈ D ∧ Ssk_wit_d(ω, c, X, u, a, i, s, x)⟫

theoremₛ Ra_s1_subset_d.def_l {ω c X D U} (h : Ra_s1_subset_d I ω c X D U) :
    Ra_def_subset_d I ω c X D U := by
  obtain_dep ⟨a,n,F,r,b,s,u,i,ha,rest⟩ := h
  exact ⟨a,n,F,r,b,s,u,i,ha.1,rest⟩

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "J" => kp_pair_l k

/-- 固定一次公式求值。截断更新后的赋值只须在实际支撑内相同。 -/
private theoremₛ ra_def_row_l {ω c X R a n F r b s u i l E H T x}
    (hw : M.IsOmega ω) (model : Smdl_d J c X R) (ha : Sformula_d J ω a n F r)
    (bw : M.mem b ω) (hs : M.IsSetFunctionFromTo J s b X) (hu : M.mem u X)
    (hi : M.mem i ω) (lw : M.mem l ω) (bound : Sbound_d J F l)
    (space : M.IsFunctionSpace J E l X) (ev : Seval_d J X R E F n H)
    (row : Rd_entry_d r T H) (hx : M.mem x X) :
    Ssk_wit_d J ω c X u a i s x ↔ ∃ t, M.mem t T ∧ Fw_env_d l X u b s i x t := by
  have sub := (hw.isOrdinal k).transitive l lw
  obtain_dep ⟨f,fill,fn⟩ := senv_fill_exists_l J Z hs hu
  obtain_dep ⟨g,upd,gn⟩ := senv_update_exists_l J Z fn hi hx
  obtainₛ W,full := ⟪ω ⟶ X⟫ using J
  rw [ssk_wit_decode_l J Z.1 bw hs fill upd, satisfies_decode_l J Z.1 model ha full]
  have read {t} (ht : M.mem t E) (agree : Senv_agree_d J l g t) :=
    (ssat_spaces_l J Z (R := R) ha.2.1 bound full space sub (fun _ h => h) ha.2.2
      ((full g).mpr gn) ht agree).trans (ssat_value_l J Z ev row t)
  constructor
  · intro yes
    letₛ t := ⟪g ↾ l⟫ using J with cut
    have tf := cut.isSetFunctionFromTo gn sub
    have agree : Senv_agree_d J l g t := fun j y hj =>
      ⟨fun p => (cut.2 j y).mpr ⟨hj,p⟩, fun p => ((cut.2 j y).mp p).2⟩
    exact ⟨t,(read ((space t).mpr tf) agree).mp yes,
      (fw_env_read_l k sub fill upd gn (fn0_of_function_l k tf)).mpr agree⟩
  · rintro ⟨t,ht,env⟩
    exact (read ((space t).mpr (fn0_function_l k env.1))
      ((fw_env_read_l k sub fill upd gn env.1).mp env)).mpr ht

/-- 当载体和结构关系是层的成员时，该层能在任意给定子域上作内部公式分离。 -/
theoremₛ Ra_def_subset_d.mem_l {ω A α C c X R D U}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lev : Ja_value_d A α C)
    (xc : M.mem X C) (rc : M.mem R C) (dc : M.mem D C) (dx : M.MemberSubset D X)
    (model : Smdl_d J c X R) (h : Ra_def_subset_d J ω c X D U) : M.mem U C := by
  obtain_dep ⟨a,n,F,r,b,s,u,i,ha,bw,hs,hu,hi,spec⟩ := h
  obtain_dep ⟨l,lw,bound⟩ := sbound_exists_l J Z hw ha.2.1
  obtain_dep ⟨E,ec,space⟩ := fillₛ ja_finite_space_l via [xc,lw]
  obtain_dep ⟨H,hc,ev⟩ := fillₛ ja_finite_eval_l via [rc,ha.2.1,bound]
  obtain_dep ⟨T,row⟩ := (ev.1.2.2 r).mp ha.2.2
  haveₛ
    tr := (ja_value_trans_l K) via [lev]
    cl := (ja_value_closed_l K) via [lev]
  have tc := (rd_entry_transitive_l tr hc row).2
  obtain_dep ⟨w,hw',nat⟩ := KPi.exists_omega_l K
  have nt j (jw : M.mem j ω) := ja_natural_mem_l Z lev xc ((nat j).mp ((hw'.eq_l Z.1 hw).symm ▸ jw))
  have sc := rd_finite_seq_mem_l Z hw cl.1 xc bw
    (hs.mono_target_l J (tr X xc))
  let φ : Delta0UnarySchema 7 := {
    code := closedₛ Formula.existsMem (.bound 1) (fw_env_m (.bound 8) (.bound 7) (.bound 6) (.bound 5)
      (.bound 4) (.bound 3) (.bound 1) .newest)
    delta0 := deltaₛ .existsMem _ (fw_env_delta_l ..) }
  let ρ : Env M 7 := ⟨fun j => [T,i,s,b,u,X,l].get j, fun _ => C⟩
  have par : ∀ j, M.mem (ρ.bound j) C := Fin.cases tc <| Fin.cases (nt i hi) <| Fin.cases sc <|
    Fin.cases (nt b bw) <| Fin.cases (tr X xc u hu) <| Fin.cases xc (Fin.cases (nt l lw) (fun j => j.elim0))
  obtain_dep ⟨V,vc,read⟩ := ja_separation_l Z oa lev dc φ ρ par
  have same : V = U := Z.1.eq_of_same_members V U fun x => by
    rw [read x,spec x]
    refine and_congr_right fun xd => ?_
    rw [ra_def_row_l Z hw model ha bw hs hu hi lw bound space ev row (dx x xd)]
    simp only [φ, schema_read, Formula.satisfies_existsMem_iff, fw_env_sat_l Z.1]
    rfl
  exact same ▸ vc

/-- Def(X,∈,A) ⊆ J_{α+1}[A]。子域可取整个原层，也可取原层中的低坐标域。 -/
theoremₛ Ra_def_subset_d.step_l {ω A α c X Y B R D U}
    (hw oa) (lx : Ja_value_d A α X) (step : Ja_step_d A X Y)
    (pred : Spred_d J c X B R) (cut : Ra_cut_d A X B)
    (dy : M.mem D Y) (dx : M.MemberSubset D X) (h : Ra_def_subset_d J ω c X D U) :
    M.mem U Y := by
  obtain_dep ⟨β,ob,ab⟩ := KP.ordinal_successor_l k oa
  obtain_dep ⟨V,lv⟩ := ja_value_exists_l K A β
  obtain rfl := ja_step_unique_l K step (ja_successor_l K oa ab lx lv)
  have ⟨cl,_,xy⟩ := ja_step_spec_l K step
  have by' := cl.2 X xy B cut
  have ry := ja_rel_mem_l Z ob lv xy by' pred
  exact h.mem_l Z hw ob lv xy ry dy dx pred.1

end
end YesMetaZFC.SetTheory.InnerModel
