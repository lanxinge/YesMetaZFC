import YesMetaZFC.SetTheory.LargeCardinal.Extender.NameLegality
import YesMetaZFC.Model.SetTheory.Internal.QuotientFormula

/-! # 在被解释的结构中逐对核验整个片段

等式两边都在原始结构中检查。即使真测试未出现在候选片段中，
相应有序对仍在原始载体内，因而也能发现遗漏。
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

set_predicate Eg_point_d / eg_point_m (ω χ x a p T) in M using (Extensional M) :=
  ⟪x ∈ T ∧ kpair0_sat_l(p,a,x) ∧ ∃ n ∈ ω, Co_inj0_d(n,χ,a)⟫

private theoremₛ eg_point_delta_l {l₀} (ω χ x a p T : Term l₀) :
    (eg_point_m ω χ x a p T).IsDelta0 :=
  .conj (.mem ..) (.conj (kpair0_delta_l ..) (.existsMem _ (co_inj0_delta_l ..)))

variable (dst : Spred_d I c X Q S)
local_alias "U" => smdl_structure_l I (R := S) dst.1.2.1
variable (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (cx : Rd_closed_d X)
    (cc : M.mem χ X) (cl : M.MemberSubset χ L) (trace : Eg_trace_d ω d L X j F)
include hw tx cx cc cl trace

private theoremₛ eg_piece_iff_l (T P : U.Domain) :
    Eg_piece_d ω χ F T.val P.val ↔ ∀ p : U.Domain, M.mem p.val P.val ↔
      ∃ a x : U.Domain, Eg_point_d ω χ x.val a.val p.val T.val ∧
        Eg_valid_d ω d L a.val x.val ∧ Eg_hit_d F a.val x.val := by
  have inside {n a x p} (nw : M.mem n ω) (inj : Co_inj0_d n χ a)
      (xt : M.mem x T.val) (tag : KPair_d M p a x) : M.mem a X ∧ M.mem x X ∧ M.mem p X := by
    have ax := rd_finite_seq_mem_l Z hw cx cc nw (fn0_function_l k (inj.1.mono_target_l (tx _ cc)))
    have xx := tx _ T.property _ xt
    exact ⟨ax,xx,cx .opair a x a ax xx ax p (rd_opair_value_l Z.1 tag)⟩
  constructor
  · intro piece p
    apply (piece p.val).trans
    constructor
    · rintro ⟨n,nw,a,inj,x,xt,tag,hit⟩
      obtain ⟨ax,xx,_⟩ := inside nw inj xt tag
      have wide := eg_support_mono_l k inj cl
      exact ⟨⟨a,ax⟩,⟨x,xx⟩,⟨xt,tag,n,nw,inj⟩,⟨n,nw,wide,((trace n nw a wide x xx).mp hit).1⟩,hit⟩
    · rintro ⟨a,x,⟨xt,tag,n,nw,inj⟩,_,hit⟩
      exact ⟨n,nw,a.val,inj,x.val,xt,tag,hit⟩
  · intro read p
    constructor
    · intro pp
      obtain_dep ⟨a,x,⟨xt,tag,n,nw,inj⟩,_,hit⟩ := (read ⟨p,tx _ P.property _ pp⟩).mp pp
      exact ⟨n,nw,a.val,inj,x.val,xt,tag,hit⟩
    · rintro ⟨n,nw,a,inj,x,xt,tag,hit⟩
      obtain ⟨ax,xx,px⟩ := inside nw inj xt tag
      have wide := eg_support_mono_l k inj cl
      exact (read ⟨p,px⟩).mpr ⟨⟨a,ax⟩,⟨x,xx⟩,⟨xt,tag,n,nw,inj⟩,
        ⟨n,nw,wide,((trace n nw a wide x xx).mp hit).1⟩,hit⟩

variable {N : Structure.{u}} {l₀ : Nat} {σ : Env N l₀} {D₀ : UnarySchema l₀} {G₀ : BinarySchema l₀}
    {name : N.Domain → M.Domain → Prop}
    (read : Iq_read_d (N := U) D₀ G₀ σ (fun p x => name p x.val))
local_alias "Def" => Iq_def_d (N := U) σ (fun p x => name p x.val)
include read

theoremₛ eg_piece_def_l (wx : M.mem ω X) {i₀ i₁ : Fin l₀}
    (iw : name (σ.bound i₀) ω) (ic : name (σ.bound i₁) χ)
    (active : Def (fun y : Fin 2 → U.Domain =>
      Eg_valid_d ω d L (y 0).val (y 1).val ∧ Eg_hit_d F (y 0).val (y 1).val)) :
    Def (fun y : Fin 2 → U.Domain => Eg_piece_d ω χ F (y 0).val (y 1).val) := by
  -- 两个常数之后依次为 x、a、待验的有序对、测试层、候选片段。
  let φ : Formula 1 7 := eg_point_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
  have closed : φ.FreeClosed := by simp -implicitDefEqProofs [φ]
  have pt : Def (fun v : Fin 7 → U.Domain =>
      Eg_point_d (v 0).val (v 1).val (v 2).val (v 3).val (v 4).val (v 5).val) := by
    apply read.define_l (pr_base_m φ) (pr_base_closed_l φ closed)
    intro η
    apply (pr_base_sat_l I k dst tx η φ (eg_point_delta_l ..)).trans
    exact eg_point_sat_l Z.1 ..
  have body := (pt.at_l i₀ (z := ⟨ω,wx⟩) iw).at_l i₁ (z := ⟨χ,cc⟩) ic
  have hit := active.subst_l (m := 5) (Fin.cases 1 (fun _ => 0))
  have some' := ((body.and_l hit).some_l read).some_l read
  have member : Def (fun v : Fin 3 → U.Domain => M.mem (v 0).val (v 2).val) := by
    apply read.define_l (pr_mem_m .newest (.bound 2)) (pr_mem_closed_l _ _ rfl rfl)
    exact fun η => pr_mem_sat_l I k dst η .newest (.bound 2)
  apply ((member.iff_l some').all_l read).congr_l
  intro y
  exact (eg_piece_iff_l Z dst hw tx cx cc cl trace (y 0) (y 1)).symm

end YesMetaZFC.SetTheory.LargeCardinal
