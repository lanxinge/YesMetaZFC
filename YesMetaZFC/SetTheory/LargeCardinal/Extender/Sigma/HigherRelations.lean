import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.DefinableRelations
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.InputTruth

/-! # 高次可定义关系的逐点提升
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d P i x y b n h H D F p u v w : M.Domain}
variable {β χ m E B J L Q U G σ ν θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j (.step θ m D σ))
include Z act

/-- 单表可定义关系连同全部参数一起送出。反向先在同一次数内选出
成功的表名字，再把名字的合法性与一级矩阵分别搬到商中。 -/
theoremₛ Eu_action_d.relation_l (ht : Ra_height_d β Y) (dst : Rth_level_d k ω b Y β m E ν)
    (named : Eu_named_d k ω θ D σ act.quot.source.model)
    {l : Nat} {Φ : (Fin l → M.Domain) → Prop} (test : Rg_def_d act.quot.source.model D σ Φ) :
    ∃ Ψ, Rg_def_d act.quot.target E ν Ψ ∧ Eu_relation_d ω d L F J Φ Ψ := by
  have uq := act.quot
  haveₛ⟨_,_,_,lx,_⟩ := uq.order
  haveₛ⟨_,_,_,_,_,height,sub⟩ := uq.source.ready.2.layer.initial
  have sx : M.MemberSubset σ X := fun _ h => sub _ ((height _).mp h).1
  have img := act.image_l Z ht uq.source.ready.2.layer.theory (fun _ h => h) dst
  haveₛ⟨χ,matrix,read⟩ := test
  haveₛ⟨ψ,formula,move⟩ := act.sigma_l Z matrix
  let Ψ := fun v : Fin l → M.Domain => ∃ w, Rg_input_d Y E ν w ∧ ψ (Fin.cases w v)
  refine ⟨Ψ,⟨_,formula,fun _ _ => Iff.rfl⟩,?_⟩
  intro ps v vals
  have node {p y} (py : Rd_entry_d p y J) := (uq.raw.node _).mp (uq.collapse.function.bound_l py).1
  have inside {e} (fe : Fn0_d L d e) {u : Fin l → M.Domain}
      (eval : ∀ i, Ew_value_d d L (ps i) e (u i)) (i : Fin l) : M.mem (u i) X := by
    haveₛ⟨x,xx,_,same⟩ := (node (vals i)).value_l k fe
    exact same _ (eval i) ▸ xx
  have law {p w} (pw : Rd_entry_d p w J) :=
    move (ps := Fin.cases p ps) (v := Fin.cases w v) (Fin.cases pw vals)
  constructor
  · rintro ⟨w,input,ok⟩
    haveₛ⟨p,_,pw⟩ := uq.collapse.onto _ (input.mem_l Z (uq.level_l Z).2.1 img.sub)
    have both := ((act.input_iff_l Z ht dst named pw).mp input).and_l Z uq.measures uq.source.omega
      ((law pw).mp ok)
    refine both.mono_l fun e fe h u eval => (read u (inside fe eval)).mpr ?_
    haveₛ⟨x,_,px,_⟩ := (node pw).value_l k fe
    exact ⟨x,h.1 _ px,h.2 (Fin.cases x u) (Fin.cases px eval)⟩
  intro yes
  let trial := fun u : Fin (l+1) → M.Domain => χ u ∧ Rg_input_d X D σ (u 0)
  have trialDef : Rg_def_d uq.source.model D σ trial := by
    haveₛ⟨x,xx⟩ := uq.source.model.1.2.1
    have id' : Rs_def_d uq.source.model (n := 2) (fun u => u 0 = u 1) :=
      rs_delta_l Z uq.source.model (ja_value_trans_l K lx) envₛ[x] (by rowₛ)
        (set! (w v _) ⟪w = v⟫) (.atom ..) (by closedₛ) (fun _ => Formula.satisfies_extensionalEq_iff_eq Z.1 ..)
    have inp : Rg_def_d uq.source.model D σ (n := 1) (fun u => Rg_input_d X D σ (u 0)) := by
      refine ⟨_,id',fun u _ => ⟨fun h => ⟨u 0,h,rfl⟩,?_⟩⟩
      rintro ⟨w,h,eq⟩
      change w = u 0 at eq
      exact eq ▸ h
    exact matrix.guard_l (inp.reindex_l (fun _ => (0 : Fin (l+1))))
  have good : Eu_true_d ω d L F ps (fun u => ∃ w, M.mem w X ∧ trial (Fin.cases w u)) := by
    refine Ew_big_d.mono_l yes fun e fe h u eval => ?_
    haveₛ⟨w,input,ok⟩ := (read _ (inside fe eval)).mp (h _ eval)
    exact ⟨w,input.mem_l Z uq.source.amenable.1 sx,ok,input⟩
  haveₛ⟨p,w,pw,hit⟩ := uq.choose_value_l Z uq.source.ready.2.layer.theory (.inr ⟨rfl,named⟩) vals trialDef good
  refine ⟨w,(act.input_iff_l Z ht dst named pw).mpr ?_,
    (law pw).mpr (Ew_big_d.mono_l hit fun _ _ h u eval => (h _ eval).1)⟩
  refine Ew_big_d.mono_l hit fun e fe h x px => ?_
  haveₛ⟨u,all⟩ := ew_tuple_l fun i => (node (vals i)).value_l k fe
  exact (h (Fin.cases x u) (Fin.cases px (fun i => (all i).2.1))).2

end YesMetaZFC.SetTheory.LargeCardinal
