import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateReindex

/-! # 变支撑外延商的有界 Łoś 定理

逐点真值和商中真值在一张命中表上一致。存在量词的正向证明允许
目标见证带有任意新支撑，反向证明直接在旧支撑上逐行选值。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω R η L a X Y N r c T S F : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

namespace Dj_gap_quot_d

/-- ρ 中各参数由同一目标坐标上的函数行表示。 -/
defₛ los_d {l : M.Models KP} (q : Dj_gap_quot_d l η X r c T S F) (L N : M.Domain)
    {n} (φ : Formula 1 n) : Prop :=
  ∀ ⦃v δ G⦄, Dj_window_d l v L δ N r X G → M.mem v η → ∀ ξ, M.mem ξ δ →
    ∀ h : Fin n → M.Domain, (∀ j, M.mem (h j) G) →
    ∀ ρ : Env (smdl_structure_l (kp_pair_l l) (R := S) q.model.2.1) n,
    (∀ j, Dj_realize_d F (h j) ξ (ρ.bound j).val) →
      Dj_at_seed_d r ξ fun i => ∀ e : Fin n → M.Domain, (∀ j, Rd_entry_d i (e j) (h j)) →
        (Formula.satisfies (⟨e,fun _ => i⟩ : Env M n) φ ↔ Formula.satisfies ρ φ)

variable (q : Dj_gap_quot_d k η X r c T S F) (m : Dj_gap_map_d k ω R η L a X Y N r)
  {n : Nat} {φ ψ χ : Formula 1 n}
local_alias "Q" => smdl_structure_l I (R := S) q.model.2.1
include q

private theoremₛ congr_l (h : q.los_d L N φ)
    (eq : ∀ {B : Structure.{u}} (ρ : Env B n), Formula.satisfies ρ φ ↔ Formula.satisfies ρ ψ) :
    q.los_d L N ψ := by
  intro v δ G w ve ξ xd g hg ρ rep
  exact (h w ve ξ xd g hg ρ rep).mono_l fun i hi e he =>
    (eq (⟨e,fun _ => i⟩ : Env M n)).symm.trans ((hi e he).trans (eq ρ))

private theoremₛ neg_l (h) : q.los_d L N (.neg φ) := by
  intro v δ G w ve ξ xd g hg ρ rep
  refine (h w ve ξ xd g hg ρ rep).mono_l fun i hi e he => ?_
  rw [Formula.satisfies_neg_iff,Formula.satisfies_neg_iff,hi e he]

private theoremₛ bool_l (op : Prop → Prop → Prop) (h) (j : q.los_d L N ψ)
    (law : ∀ {B : Structure.{u}} (ρ : Env B n),
      Formula.satisfies ρ χ ↔ op (Formula.satisfies ρ φ) (Formula.satisfies ρ ψ)) :
    q.los_d L N χ := by
  intro v δ G w ve ξ xd g hg ρ rep
  refine (w.inter_l Z (h w ve ξ xd g hg ρ rep) (j w ve ξ xd g hg ρ rep)).mono_l fun i hi e he => ?_
  rw [law,law ρ,hi.1 e he,hi.2 e he]

private theoremₛ and_l (h j) : q.los_d L N (.conj φ ψ) :=
  q.bool_l Z And h j fun _ => Formula.satisfies_conj_iff ..

private theoremₛ mem_l (s t : Term n) (cs : s.freeSupport = []) (ct : t.freeSupport = []) :
    q.los_d L N (.mem s t) := by
  cases s with
  | free => cases cs
  | bound i =>
    cases t with
    | free => cases ct
    | bound j =>
      intro v δ G w ve ξ xd g hg ρ rep
      let x : Dj_term_m G δ := ⟨g i,ξ,hg i,xd⟩
      let y : Dj_term_m G δ := ⟨g j,ξ,hg j,xd⟩
      have xp : (w.term_l Z x ve).pads x := ⟨rfl,fun _ _ h => h⟩
      have yp : (w.term_l Z y ve).pads y := ⟨rfl,fun _ _ h => h⟩
      have hit := w.simultaneous_l Z (x := x) (y := y) xd rfl rfl (w.member _ _ x.member y.member)
      refine hit.mono_l fun a ha e he => ?_
      rw [Formula.satisfies_mem_iff,Formula.satisfies_mem_iff]
      exact (ha (e i) (e j) (he i) (he j)).trans ((w.test_iff_l Z xp yp).symm.trans
        (q.member (x := w.term_l Z x ve) (y := w.term_l Z y ve) (rep i) (rep j)).symm)

include m

private theoremₛ equality_l (s t cs ct) : q.los_d L N (Formula.extensionalEq s t) := by
  cases s with
  | free => cases cs
  | bound i =>
    cases t with
    | free => cases ct
    | bound j =>
      intro v δ G w ve ξ xd g hg ρ rep
      let x : Dj_term_m G δ := ⟨g i,ξ,hg i,xd⟩
      let y : Dj_term_m G δ := ⟨g j,ξ,hg j,xd⟩
      have xp : (w.term_l Z x ve).pads x := ⟨rfl,fun _ _ h => h⟩
      have yp : (w.term_l Z y ve).pads y := ⟨rfl,fun _ _ h => h⟩
      have hit := w.simultaneous_l Z (x := x) (y := y) xd rfl rfl (w.equal _ _ x.member y.member)
      refine hit.mono_l fun a ha e he => ?_
      rw [Formula.satisfies_extensionalEq_iff_eq Z.1,Formula.satisfies_extensionalEq_iff_eq (q.extensional_l Z m)]
      exact (ha (e i) (e j) (he i) (he j)).trans ((w.test_iff_l Z xp yp).symm.trans
        ((q.equal (x := w.term_l Z x ve) (y := w.term_l Z y ve) (rep i) (rep j)).symm.trans Subtype.ext_iff.symm))


/-- 目标存在的见证不一定由原支撑读出。扩域后拉回原来的反例表，
在共同坐标处让它和新见证的真值表相交。 -/
private theoremₛ exists_l (t ct) {θ : Formula 1 (n+1)} (d : θ.IsDelta0) (c' : θ.FreeClosed)
    (child : q.los_d L N θ) : q.los_d L N (Formula.existsMem t θ) := by
  let χ : Formula 1 (n+1) := .conj (.mem .newest t.weaken) θ
  let φ := Formula.existsMem t θ
  have free := (Definitional.Term.freeSupport_weaken _).trans ct
  have guard : q.los_d L N χ := q.and_l Z (q.mem_l Z .newest t.weaken rfl free) child
  have body {B : Structure.{u}} (ρ : Env B n) v : Formula.satisfies (ρ.push v) χ ↔
      B.mem v (t.eval ρ) ∧ Formula.satisfies (ρ.push v) θ := by
    simp only [χ,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,Definitional.Term.eval_newest,
      Definitional.Term.eval_weaken]
  intro v δ G w ve ξ xd g hg ρ rep
  have step {u γ H} (b : Dj_window_d k u L γ N r X H) (ue : M.mem u η) ζ (zd : M.mem ζ γ)
      (f : Fin n → M.Domain) (hf : ∀ i, M.mem (f i) H)
      (val : ∀ i, Dj_realize_d F (f i) ζ (ρ.bound i).val) (h : M.Domain) (hh : M.mem h H)
      (z : Q.Domain) (hv : Dj_realize_d F h ζ z.val) :=
    guard b ue ζ zd (Fin.cases h f) (Fin.cases hh hf) (ρ.push z) (by
      intro j
      induction j using Fin.cases with
      | zero => exact hv
      | succ i => simpa only [Fin.cases_succ,Env.push,fin_cases_succ] using val i)
  by_cases hit : Formula.satisfies ρ φ
  · obtain_dep ⟨z,zt,sat⟩ := (Formula.satisfies_existsMem_iff ..).mp hit
    obtain_dep ⟨y,yz⟩ := q.onto z.val z.property
    obtain_dep ⟨A,al,read⟩ := w.choice.trace g hg (.existsMem t d)
      ((Formula.existsMem_freeClosed ..).mpr ⟨ct,c'⟩)
    suffices yes : Dj_at_seed_d r ξ (Dj_point_d g φ) by
      refine (w.inter_l Z (w.principal_l Z xd) yes).mono_l ?_
      exact fun i hi e he => iff_of_true ((dj_point_env_l (fun j => w.functions _ (hg j))
        hi.1 e he φ).mp hi.2) hit
    apply (w.dichotomy_l Z xd al read).resolve_right
    intro no
    obtain_dep ⟨u,ue,lu,vu,yu⟩ := ja_inner_limit_pair_l Z (m.limit_l Z) m.source m.height ve y.low
    obtain_dep ⟨γ,H,b⟩ := m.window_l Z ue lu
    have og : M.IsOrdinal γ := by transferₛ from lu.1 via b.delta using [b.move] reading KP.ord0_sat_l
    have dg : M.mem δ γ := by transferₛ from vu via b.delta using [w.move,b.move] reading Formula.satisfies_mem_iff
    have yg : M.mem y.image γ := by transferₛ from yu via b.delta using [y.move,b.move] reading Formula.satisfies_mem_iff
    obtain_dep ⟨ζ,p,l,zd,xp,yl⟩ := b.joint (og.transitive δ dg ξ xd) (og.transitive y.image yg y.pt y.index)
    obtain_dep ⟨f,rows⟩ := q.args_l Z b ue lu zd w ve vu xd xp g hg (fun j => (ρ.bound j).val) rep
    obtain_dep ⟨h,hh,hz,_⟩ := q.reindex_l Z b ue lu zd yu yl yz
    have hf j := (rows j).1
    have test := step b ue ζ zd f hf (fun j => (rows j).2.1) h hh z hz
    obtain_dep ⟨i,⟨j,ij,jv,miss⟩,ok⟩ :=
      b.realize_l Z (b.pull_l Z zd xp (w.inter_l Z (w.principal_l Z xd) no)) test
    have iu := (xp.1.bound_l ij).1
    obtain_dep ⟨a,_,ia⟩ := (b.functions _ hh).2.1 i iu
    obtain_dep ⟨e,he⟩ := dj_point_coords_l (fun j => b.functions _ (hf j)) iu
    have good := (ok (Fin.cases a e) (Fin.cases ia he)).mpr ((body ρ z).mpr ⟨zt,sat⟩)
    let σ : Env M n := ⟨e,fun _ => j⟩
    have closed : χ.FreeClosed := ⟨⟨rfl,free⟩,c'⟩
    have val := (body σ a).mp ((Formula.closed_env_l χ closed
      (funext (Fin.cases rfl (fun _ => rfl)))).mp good)
    exact miss ⟨e,fun t => (rows t).2.2 i j ij jv _ (he t),(Formula.satisfies_existsMem_iff ..).mpr ⟨a,val⟩⟩
  · obtain_dep ⟨h,hh,sel⟩ := w.choice.select g hg t ct d c'
    let y := w.term_l Z (⟨h,ξ,hh,xd⟩ : Dj_term_m G δ) ve
    obtain_dep ⟨z,zt,yz⟩ := q.total y
    refine (w.inter_l Z (w.principal_l Z xd) (step w ve ξ xd g hg rep h hh ⟨z,zt⟩ yz)).mono_l ?_
    intro i hi e he
    refine iff_of_false (fun ex => ?_) hit
    obtain_dep ⟨u,hu,sat⟩ := sel i hi.1 ⟨e,he,ex⟩
    exact hit ((Formula.satisfies_existsMem_iff ..).mpr ⟨⟨z,zt⟩,(body ρ ⟨z,zt⟩).mp ((hi.2 u hu).mp sat)⟩)

private theoremₛ forall_l (t ct) {θ : Formula 1 (n+1)} (d : θ.IsDelta0) (c' : θ.FreeClosed)
    (child) : q.los_d L N (Formula.forallMem t θ) := by
  refine q.congr_l Z (q.neg_l Z (q.exists_l Z m t ct (.neg d) c' (q.neg_l Z child))) ?_
  intro B ρ
  simp only [Formula.satisfies_forallMem_iff,Formula.satisfies_neg_iff,Formula.satisfies_existsMem_iff,
    not_exists,not_and,Classical.not_not]

private theoremₛ subset_l (s t cs ct) : q.los_d L N (Formula.subset s t) := by
  have free := (Definitional.Term.freeSupport_weaken _).trans ct
  refine q.congr_l Z (ψ := Formula.subset s t) (q.forall_l Z m s cs (.mem .newest t.weaken) ⟨rfl,free⟩
    (q.mem_l Z .newest t.weaken rfl free)) ?_
  intro B ρ
  simp only [Formula.satisfies_subset_iff,Formula.satisfies_forallMem_iff,Formula.satisfies_mem_iff,
    Definitional.Term.eval_newest,Definitional.Term.eval_weaken]

/-- 每个闭合的有界公式在变支撑商中满足逐点真值定理。 -/
theoremₛ los_l (d : φ.IsDelta0) (closed : φ.FreeClosed) : q.los_d L N φ := by
  induction d with
  | falsum =>
    intro _ _ _ w _ ξ xd _ _ _ _
    exact (w.principal_l Z xd).mono_l fun _ _ _ _ => by simp only [Formula.satisfies_falsum_iff]
  | truth =>
    intro _ _ _ w _ ξ xd _ _ _ _
    exact (w.principal_l Z xd).mono_l fun _ _ _ _ => by simp only [Formula.satisfies_truth_iff]
  | mem s t => exact q.mem_l Z s t closed.1 closed.2
  | atom r _ args =>
    cases r with
    | extensionalEq =>
      refine q.congr_l Z (q.equality_l Z m (args 0) (args 1) (closed 0) (closed 1)) ?_
      intro B ρ
      rw [Formula.satisfies_atom_extensionalEq_iff,Formula.satisfies_extensionalEq_iff]
    | subset =>
      refine q.congr_l Z (q.subset_l Z m (args 0) (args 1) (closed 0) (closed 1)) ?_
      intro B ρ
      rw [Formula.satisfies_atom_subset_iff,Formula.satisfies_subset_iff]
  | neg _ ih => exact q.neg_l Z (ih closed)
  | conj _ _ p r => exact q.and_l Z (p closed.1) (r closed.2)
  | disj _ _ p r => exact q.bool_l Z Or (p closed.1) (r closed.2) fun _ => Formula.satisfies_disj_iff ..
  | imp _ _ p r => exact q.bool_l Z (fun a b => a → b) (p closed.1) (r closed.2) fun _ => Formula.satisfies_imp_iff ..
  | iff _ _ p r => exact q.bool_l Z Iff (p closed.1) (r closed.2) fun _ => Formula.satisfies_iff_iff ..
  | forallMem t d ih =>
    obtain ⟨ht,hc⟩ := (Formula.forallMem_freeClosed ..).mp closed
    balance [q.forall_l,ih]
  | existsMem t d ih =>
    obtain ⟨ht,hc⟩ := (Formula.existsMem_freeClosed ..).mp closed
    balance [q.exists_l,ih]

end Dj_gap_quot_d
end YesMetaZFC.SetTheory.InnerModel
