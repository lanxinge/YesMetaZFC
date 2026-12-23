import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterTermBound

/-! # 同一程序的全部低输入共享生成界
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j d f i y a b r A n z t h D F p v α : M.Domain}
variable {η m B W ρ θ K l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X) {g : Ru_kind M}
include Z hw oa lx hs cl

/-- 代表图的程序号和附加参数均可在代入任何实参之前取定。 -/
theoremₛ rp_program_l (low : g.low X) (graph : Ru_graph_d k ω c X g f) :
    ∃ a n F r i h, Ss1_formula_d I ω a n F r ∧ M.mem i ω ∧ M.mem h X ∧
      ∀ t y, M.mem t X → M.mem y X → (Rp_compute_d hs g y h a i t ↔ Rd_entry_d t y f) := by
  cases g with
  | one =>
    have entry := Ra_s1_subset_d.entry_l Z hs hw oa lx cl graph
    have rev : Rs_def_d hs (n := 2) (fun v => Rd_entry_d (v 1) (v 0) f) :=
      entry.reindex_l (Fin.cases (1 : Fin 2) fun _ => 0)
    haveₛ⟨a,n,F,r,i,h,code,iw,hx,read⟩ := Rs_def_d.binary_program_l Z hs hw
      (ja_value_trans_l K lx) cl.1 (Φ := fun y t => Rd_entry_d t y f) rev
    exact ⟨a,n,F,r,i,h,code,iw,hx,fun t y tx yx =>
      (rs_run_iff_l Z hs hw oa lx cl yx tx code iw hx).trans (read t y tx yx)⟩
  | step _ _ _ _ => exact Rg_set_d.program_l Z hw oa lx hs cl low graph

/-- 整张代表图的值有共同的生成界。只需给图的固定参数取一次低名，
再与任意低输入上运行的同一程序复合。不要求值域在源层内成集。 -/
theoremₛ Ru_top_d.values_l (top : Ru_top_d k ω c X θ d n D ρ g)
    (px : M.mem p X) (gen : Rp_gen_d ω ρ hs g p) (br : M.mem b ρ)
    (graph : Ru_graph_d k ω c X g f) (fn : Fn0_d W X f)
    (small : ∀ t, M.mem t W → ∃ m, M.mem m ω ∧ Fn0_d m d t) :
    ∃ η, M.mem η ρ ∧ M.IsLimitOrdinal η ∧ M.mem b η ∧
      ∀ t y, Rd_entry_d t y f → Rp_term_d ω η hs g p y := by
  haveₛ⟨low,j,jw,joint⟩ := top.prior.ready.joint_l Z hw oa lx hs cl
  haveₛ⟨a,l,F,r,i,h,code,iw,hx,read⟩ := rp_program_l Z hw oa lx hs cl low graph
  haveₛ⟨η,er,lim,de,be,first⟩ := top.layer.term_bound_l Z hw hs top.low br (gen h hx)
  haveₛ⟨_,_,_,_,_,height,sub⟩ := top.layer.initial
  have tr := ja_value_trans_l K lx
  have ex := sub _ ((height _).mp er).1
  refine ⟨η,er,lim,be,fun t y ty => ?_⟩
  haveₛ⟨m,mw,ft⟩ := small _ (fn.bound_l ty).1
  have tf := fn0_function_l k (ft.mono_target_l (lim.1.transitive _ de))
  have key : Rp_key_d k ω η a i t := ⟨l,F,r,m,code,iw,mw,tf⟩
  have tx := rd_finite_seq_mem_l Z hw cl.1 hx mw (tf.mono_target_l I (tr _ ex))
  refine first.apply_l Z hw oa lx hs low lim (tr _ ex) px hx jw joint key fun z zx => ?_
  exact (read t z tx zx).trans ⟨fun tz => (fn0_function_l k fn).1.2 _ _ _ tz ty,fun eq => eq.symm ▸ ty⟩

end YesMetaZFC.SetTheory.InnerModel
