import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTestPredicate

/-! # 高阶商的逐点 Σ₁ 真值

目标有见证时，扩大支撑，将该见证与原实参放在同一行。若原成功表未被命中，
新坐标上可以同时实现失败与成功，矛盾。反向只需在原坐标取规范选值项。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Dj_pred_los_d
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω R η L a X N r Ξ c S d V T : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {t : Dj_collapse_m k R η L a X N r Ξ} {src : Spred_d I c X R S} {dst : Spred_d I d t.U V T}
  (h : Dj_pred_los_d t src dst) {n : Nat}
local_alias "Src" => smdl_structure_l I (R := S) src.1.2.1
local_alias "Dst" => smdl_structure_l I (R := T) dst.1.2.1
local_alias "Truth" => t.truth_d src dst
include h

private theoremₛ exists_l {φ : Formula 1 (n+1)} (pr : Pr_sigma1_d φ) (cl : φ.FreeClosed)
    (ih : Truth φ) : Truth (.existsE φ) := by
  intro s f fw σ out
  obtain_dep ⟨W,g,wl,gw,wv,select⟩ := h.select s f fw pr cl
  by_cases yes : Formula.satisfies σ (.existsE φ)
  · obtain_dep ⟨y,sat⟩ := (Formula.satisfies_exists_iff ..).mp yes
    suffices hit : Dj_at_seed_d r s.ξ (fun i => M.mem i W) by
      refine hit.mono_l fun i iw ρ args => iff_of_true ?_ yes
      exact (Formula.satisfies_exists_iff ..).mpr ((select i (wv i iw) ρ args).1.mp iw)
    apply (s.win.dichotomy_l Z s.coord wl (P := fun i => M.mem i W)
      (fun i => ⟨fun iw => ⟨wv i iw,iw⟩,And.right⟩)).resolve_right
    intro no
    obtain_dep ⟨u,p,l,proj,lu,ly⟩ := t.add_l Z s y.property
    obtain_dep ⟨b,bu,rows,back⟩ := proj.args_l Z t s (b := fun j => (σ.bound j).val) fw out
    have test := ih u (Fin.cases l b) (Fin.cases lu bu) (σ.push y) (Fin.cases ly rows)
    have miss := u.win.pull_l Z u.coord proj.1 (s.win.inter_l Z (s.win.principal_l Z s.coord) no)
    obtain_dep ⟨i,⟨j,ij,jv,jw⟩,ok⟩ := u.win.realize_l Z miss test
    have iv := (proj.1.1.bound_l ij).1
    obtain_dep ⟨ρ,vals⟩ := u.env_l Z src iv bu
    obtain_dep ⟨z,zx,iz⟩ := (u.win.functions _ lu).2.1 i iv
    let w : Src.Domain := ⟨z,zx⟩
    have good := (ok (ρ.push w) (Fin.cases iz vals)).mpr sat
    exact jw ((select j jv ρ (fun a => back i j ij jv a _ (vals a))).1.mpr ⟨w,good⟩)
  · obtain_dep ⟨z,zu,gz⟩ := t.total_l Z s gw
    let y : Dst.Domain := ⟨z,zu⟩
    have test := ih s (Fin.cases g f) (Fin.cases gw fw) (σ.push y) (Fin.cases gz out)
    refine (s.win.inter_l Z (s.win.principal_l Z s.coord) test).mono_l ?_
    intro i hit ρ args
    refine iff_of_false (fun ex => ?_) yes
    obtain ⟨read,pick⟩ := select i hit.1 ρ args
    obtain_dep ⟨x,xx,ix⟩ := (s.win.functions _ gw).2.1 i hit.1
    let v : Src.Domain := ⟨x,xx⟩
    have good := pick (read.mpr ((Formula.satisfies_exists_iff ..).mp ex)) v ix
    exact yes ((Formula.satisfies_exists_iff ..).mpr ⟨y,(hit.2 (ρ.push v) (Fin.cases ix args)).mp good⟩)

omit h in
private theoremₛ member_l {x y : Term n} (cl : (pr_mem_m x y).FreeClosed) :
    Truth (pr_mem_m x y) := by
  obtain ⟨i,rfl⟩ := rt_term_l x cl.1.1
  obtain ⟨j,rfl⟩ := rt_term_l y cl.1.2
  intro s f fw σ out
  have a := t.delta_l Z s (φ := .mem (.bound i) (.bound j)) (.mem ..) ⟨rfl,rfl⟩
    f fw (pr_env_l I (hs := dst) σ) out
  refine a.mono_l ?_
  intro v ok ρ args
  rw [pr_mem_sat_l I k src,pr_mem_sat_l I k dst]
  exact ok (fun i => (ρ.bound i).val) args

omit h in
private theoremₛ neg_l {φ : Formula 1 n} (ok : Truth φ) : Truth (.neg φ) := by
  intro s f fw σ out
  apply (ok s f fw σ out).mono_l
  intro i hit ρ arg
  rw [Formula.satisfies_neg_iff,Formula.satisfies_neg_iff]
  exact not_congr (hit ρ arg)

private theoremₛ some_l {φ : Formula 1 (n+1)} {x : Term n} (hd : Pr_delta_d φ)
    (cl : (pr_some_m x φ).FreeClosed) (ih : Truth φ) : Truth (pr_some_m x φ) := by
  apply h.exists_l Z (.bounded (.conj (.member _ _) hd)) cl
  intro s f fw σ out
  have mem := member_l Z (t := t) (src := src) (dst := dst)
    (x := .newest) (y := x.weaken) cl.1 s f fw σ out
  refine (s.win.inter_l Z mem (ih s f fw σ out)).mono_l ?_
  intro i hit ρ arg
  rw [Formula.satisfies_conj_iff,Formula.satisfies_conj_iff]
  exact and_congr (hit.1 ρ arg) (hit.2 ρ arg)

/-- 从对角原子和纯集合语言开始，同时处理带谓词的有界量词。
有界量词的反例也由相同的逐点选择给出。 -/
theoremₛ bounded_l {φ : Formula 1 n} (hd : Pr_delta_d φ) (cl : φ.FreeClosed) : Truth φ := by
  induction hd with
  | @pure n p d =>
    intro s f fw σ out
    have cp := pr_base_closed_inv_l p cl
    have val := t.delta_l Z s d cp f fw (pr_env_l I (hs := dst) σ) out
    refine val.mono_l ?_
    intro i hit ρ arg
    rw [pr_base_sat_l I k src (ja_value_trans_l (ZF.models_kpi_l Z) t.family.level) ρ p d,
      pr_base_sat_l I k dst t.iso.transitive σ p d]
    refine Iff.trans ?_ (hit (fun j => (ρ.bound j).val) arg)
    exact Formula.closed_env_l p cp rfl
  | predicate x =>
    obtain ⟨j,rfl⟩ := rt_term_l x cl.1
    intro s f fw σ out
    refine (h.predicate s (fw j) (out j)).mono_l ?_
    intro i hit ρ arg
    rw [Formula.satisfies_mem_iff,Formula.satisfies_mem_iff]
    exact (spred_read_l I k src _ (ρ.bound j).val).1.trans
      ((hit _ (arg j)).trans (spred_read_l I k dst _ (σ.bound j).val).1.symm)
  | member x y => exact member_l Z cl
  | neg _ ih => exact neg_l Z (ih cl)
  | conj _ _ ih jh | disj _ _ ih jh | imp _ _ ih jh | iff _ _ ih jh =>
    intro s f fw σ out
    refine (s.win.inter_l Z (ih cl.1 s f fw σ out) (jh cl.2 s f fw σ out)).mono_l ?_
    intro i hit ρ arg
    simp only [Formula.satisfies_conj_iff,Formula.satisfies_disj_iff,Formula.satisfies_imp_iff,
      Formula.satisfies_iff_iff,hit.1 ρ arg,hit.2 ρ arg]
  | some _ hd ih => exact h.some_l Z hd cl (ih cl.2)
  | @all n x φ hd ih =>
    have no := neg_l Z (h.some_l Z (x := x) (.neg hd) ⟨cl.1,cl.2⟩ (neg_l Z (ih cl.2)))
    intro s f fw σ out
    refine (no s f fw σ out).mono_l ?_
    intro i hit ρ arg
    simpa only [pr_some_m,pr_all_m,Formula.satisfies_neg_iff,Formula.satisfies_exists_iff,
      Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,Formula.satisfies_conj_iff,
      not_exists,not_and,Classical.not_not] using hit ρ arg

theoremₛ sigma_l {φ : Formula 1 n} (pr : Pr_sigma1_d φ) (cl : φ.FreeClosed) : Truth φ := by
  induction pr with
  | bounded d => exact h.bounded_l Z d cl
  | existsE p ih => exact h.exists_l Z p cl (ih cl)

end YesMetaZFC.SetTheory.InnerModel.Dj_pred_los_d
