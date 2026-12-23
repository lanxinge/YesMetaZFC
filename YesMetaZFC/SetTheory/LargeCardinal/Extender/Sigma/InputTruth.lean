import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.DegreeLos

/-! # 可查询整表输入的双向判定
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d P i x b t h H D F p u v w β : M.Domain}
variable {χ m E B J L Q U G N σ ν θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 把三元组属于查询域这件事本身编为单表存在块。 -/
private theoremₛ eu_input_formula_l :
    ∃ φ : Formula 1 4, Pr_sigma1_d φ ∧ φ.FreeClosed ∧
      ∀ {X c B R D σ}, ∀ hs : Spred_d I c X B R, M.TransitiveSet X → M.MemberSubset σ X →
        ∀ w, M.mem w X → (Rg_block_d hs D σ φ (fun _ => w) ↔ Rg_input_d X D σ w) := by
  let χ := set! (i x t w) ⟪⌜rd_triple0_m⌝ₚ(w,i,x,t)⟫
  have d : χ.IsDelta0 := rd_triple0_delta_l ..
  have hc : χ.FreeClosed := by closedₛ
  have cl := pr_base_closed_l χ hc
  refine ⟨pr_base_m χ,.bounded (.pure d),cl,?_⟩
  intro X c B R D σ hs tr sx w wx
  let N := smdl_structure_l I (R := R) hs.1.2.1
  have check {i x t} (ix : M.mem i X) (xx : M.mem x X) (tx : M.mem t X) :
      Rs_sat_d hs (pr_base_m χ) (Fin.cases i (Fin.cases x (Fin.cases t (fun _ : Fin 1 => w)))) ↔
        Rd_triple_d w i x t := by
    let η : Env N 4 := envₛ[⟨i,ix⟩,⟨x,xx⟩,⟨t,tx⟩,⟨w,wx⟩]
    have eq : (fun j => (η.bound j).val) =
        Fin.cases i (Fin.cases x (Fin.cases t (fun _ : Fin 1 => w))) := by rowₛ
    rw [← eq,rs_sat_iff_l hs cl,pr_base_sat_l I k hs tr _ _ d]
    exact rd_triple0_sat_l Z.1 _ (.bound 3) (.bound 0) (.bound 1) (.bound 2)
  constructor
  · rintro ⟨t,tx,x,xx,i,ix,yes,low,hit⟩
    exact ⟨i,low,x,xx,t,tx,hit,(check ix xx tx).mp yes⟩
  rintro ⟨i,low,x,xx,t,tx,hit,key⟩
  exact ⟨t,tx,x,xx,i,sx _ low,(check (sx _ low) xx tx).mpr key,low,hit⟩

variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j (.step θ m D σ))
include Z act

theoremₛ Eu_action_d.input_iff_l (ht : Ra_height_d β Y) (dst : Rth_level_d k ω b Y β m E ν)
    (named : Eu_named_d k ω θ D σ act.quot.source.model) (pw : Rd_entry_d p w J) :
    Rg_input_d Y E ν w ↔ Ew_big_d ω d L F (fun e =>
      ∀ u, Ew_value_d d L p e u → Rg_input_d X D σ u) := by
  have uq := act.quot
  haveₛ⟨φ,s1,hc,read⟩ := eu_input_formula_l Z
  haveₛ⟨_,_,_,lx,_⟩ := uq.order
  haveₛ⟨_,_,_,_,_,height,sub⟩ := uq.source.ready.2.layer.initial
  have sx : M.MemberSubset σ X := fun _ h => sub _ ((height _).mp h).1
  have img := act.image_l Z ht uq.source.ready.2.layer.theory (fun _ h => h) dst
  have line := act.degree_los_l Z ht dst named s1 hc (ps := fun _ => p) (v := fun _ => w) (fun _ => pw)
  have test := read (D := D) uq.source.model (ja_value_trans_l K lx) sx
  have node := (uq.raw.node _).mp (uq.collapse.function.bound_l pw).1
  have inside {e u} (fe : Fn0_d L d e) (pu : Ew_value_d d L p e u) : M.mem u X := by
    haveₛ⟨v,vx,_,same⟩ := node.value_l k fe
    exact same _ pu ▸ vx
  refine (read (D := E) uq.target uq.collapse.transitive img.sub w
    (uq.collapse.function.bound_l pw).2).symm.trans (line.trans ⟨?_,?_⟩)
  · exact fun h => Ew_big_d.mono_l h fun _ fe ok u pu =>
      (test u (inside fe pu)).mp (ok (fun _ => u) (fun _ => pu))
  intro h
  refine h.mono_l fun _ fe hit v eval => ?_
  have eq : (fun _ : Fin 1 => v 0) = v := by rowₛ
  exact eq ▸ (test _ (inside fe (eval 0))).mpr (hit _ (eval 0))

end YesMetaZFC.SetTheory.LargeCardinal
