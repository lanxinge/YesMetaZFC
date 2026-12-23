import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeKinds

/-! # 定义域上的单值关系收集
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R d f i x y A n z h D p u v α E B σ θ : M.Domain}
variable {K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl
variable {g : Ru_kind M} (support : Ru_ready_d k ω c X d g)
include support

omit cl in
/-- 将一元关系在整个载体上收集为实际的内部程序图。 -/
theoremₛ Ru_ready_d.collect_l {Φ : M.Domain → Prop}
    (test : Ru_def_d hs g (n := 1) (fun v => Φ (v 0))) :
    ∃ E, Ru_graph_d k ω c X g E ∧ ∀ z, M.mem z E ↔ M.mem z X ∧ Φ z := by
  have tr := ja_value_trans_l K lx
  cases g with
  | one => exact Rs_def_d.set_l Z hs hw tr test (fun _ h => h)
  | step θ n D σ =>
    obtain ⟨_,stage⟩ := support
    haveₛ⟨_,_,_,_,_,ht,sub⟩ := stage.layer.initial
    exact Rg_def_d.set_l Z hw hs (fun i h => sub _ ((ht i).mp h).1)
      tr (ja_value_closed_l K oa lx).1 test (Φ := Φ)

/-- 只在有解的集合 D 上收集选值。定义域外的真值无关紧要。 -/
theoremₛ Ru_ready_d.function_l (dx : M.mem D X) {Φ Ψ : M.Domain → M.Domain → Prop}
    (test : Ru_def_d hs g (n := 2) (fun v => Ψ (v 0) (v 1)))
    (pick : ∀ x, M.mem x D → ∃ y, M.mem y X ∧ Φ y x ∧
      ∀ z, M.mem z X → (Ψ z x ↔ z = y)) :
    ∃ f, Fn0_d D X f ∧ Ru_graph_d k ω c X g f ∧ ∀ x y, Rd_entry_d x y f → Φ y x := by
  have tr := ja_value_trans_l K lx
  have rules := support.rules_l Z hw oa lx hs cl
  have tag : Rs_def_d hs (n := 3) (fun v => M.mem (v 1) D ∧ KPair_d M (v 2) (v 1) (v 0)) := by
    refine rs_delta_l Z hs (n := 3) tr envₛ[D] (by rowₛ)
      (set! (y x p D) ⟪x ∈ D ∧ ⌜kpair0_m⌝ₚ(p,x,y)⟫)
      (.conj (.mem ..) (kpair0_delta_l ..)) (by closedₛ) ?_
    exact fun _ => (Formula.satisfies_conj_iff ..).trans
      (and_congr (Formula.satisfies_mem_iff ..) (kpair0_sat_l Z.1 ..))
  let rel := fun p => ∃ x, M.mem x X ∧ ∃ y, M.mem y X ∧
    (M.mem x D ∧ KPair_d M p x y) ∧ Ψ y x
  have body := rules.conj (support.first_l Z hw oa lx hs tag)
    (rules.rename test (fun i => i.castSucc))
  have def' : Ru_def_d hs g (n := 1) (fun v => rel (v 0)) := rules.ex (rules.ex body)
  haveₛ⟨f,graph,read⟩ := support.collect_l Z hw oa lx hs def' (Φ := rel)
  have value {x y} (xy : Rd_entry_d x y f) : M.mem x D ∧ M.mem y X ∧ Ψ y x := by
    obtain ⟨p,key,pf⟩ := xy
    haveₛ⟨_,_,_,_,yx,⟨xd,tag⟩,ok⟩ := (read _).mp pf
    obtain ⟨rfl,rfl⟩ := I.injective tag key
    exact ⟨xd,yx,ok⟩
  refine ⟨f,⟨?_,?_,?_⟩,graph,?_⟩
  · intro p pf
    haveₛ⟨_,x,_,y,yx,⟨xd,key⟩,_⟩ := (read _).mp pf
    exact ⟨x,xd,y,yx,key⟩
  · intro x xd
    haveₛ⟨y,yx,_,only⟩ := pick _ xd
    have xx := tr _ dx _ xd
    haveₛ⟨p,px,key⟩ := cl.1.pair_l k xx yx
    exact ⟨y,yx,p,key,(read _).mpr ⟨px,x,xx,y,yx,⟨xd,key⟩,(only _ yx).mpr rfl⟩⟩
  · intro x xd y yx z zx xy xz
    haveₛ⟨_,_,_,only⟩ := pick _ xd
    exact ((only _ yx).mp (value xy).2.2).trans
      ((only _ zx).mp (value xz).2.2).symm
  intro x y xy
  obtain ⟨xd,yx,ok⟩ := value xy
  haveₛ⟨u,_,h,only⟩ := pick _ xd
  exact ((only _ yx).mp ok).symm ▸ h

end YesMetaZFC.SetTheory.InnerModel
