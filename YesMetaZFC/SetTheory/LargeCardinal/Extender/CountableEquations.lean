import YesMetaZFC.SetTheory.LargeCardinal.Extender.CountableReflection
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateReflectMap
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCountableLine

/-! # 同一次反射中的测度测试和共同值等式

B 是大集列，F 是低代表函数列。Q、Q' 分别记录两列的支撑位置。
L 枚举第一根中要同步的点。反射句只含这些低参数和第一根的两份结构。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ m u' v' w' E E' B B' J L Q s T c' r : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {L₀ D₁ B₀ B₁ T₁ I₀ I₁ σ₀ σ₁ F₀ F₁ j₁ π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

set_predicate Ew_equations_d / ew_equations_m (ω d V T U F Q L j g) in M :=
  ⟪∀ i ∈ ω, ∃ f ∈ V, ∃ q ∈ T, ∃ x ∈ U, rd_entry0_sat_l(i,f,F) ∧
    rd_entry0_sat_l(i,q,Q) ∧ rd_entry0_sat_l(i,x,L) ∧ ∃ n ∈ ω, Fn0_d(n,ω,q) ∧
    ∃ t ∈ V, ∃ y ∈ V, Cp0_d(n,ω,d,q,g,t) ∧ rd_entry0_sat_l(t,y,f) ∧ rd_entry0_sat_l(x,y,j)⟫

theoremₛ ew_equations_delta_l {l} (ω d V T U F Q L j g : Term l) :
    (ew_equations_m ω d V T U F Q L j g).IsDelta0 :=
  .forallMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.existsMem _
      (.conj (fn0_delta_l ..) (.existsMem _ (.existsMem _ (.conj (cp0_delta_l ..)
        (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))))))))))

variable (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I χ) (wc : M.mem ω χ)
    (hh : H_d I χ W) (tn : M.TransitiveSet N) (cl : Rd_closed_d N) (wn : M.mem ω N)
    (closed : ∀ f, Fn0_d ω N f → M.mem f N) (emb : Spred_s1_emb_d I N H W H' σ)
    (dz : Rd_entry_d d ζ σ) (tv : M.TransitiveSet V) (vv : Rd_entry_d V V' σ)
include hw reg wc hh tn cl wn closed emb dz tv vv
variable (tu : M.TransitiveSet U) (size : M.CardinalLessOrEqual I U ω)
    (yy : Rd_entry_d Y Y' σ) (pp : Rd_entry_d P P' σ) (up : Spred_emb_d I ω U D Y' P' j)
include tu size yy pp up

theoremₛ ew_pair_reflect_l (space : Fseq_space_d I ω ω T)
    (fq : Fn0_d ω T Q) (fq' : Fn0_d ω T Q') (fl : Fn0_d ω U L)
    (fb : Fn0_d ω V B) (ff : Fn0_d ω V F) (fg : Fn0_d ω ζ g)
    (tests : ∀ i E q, Rd_entry_d i E B → Rd_entry_d i q Q →
      ∃ n E', M.mem n ω ∧ Fn0_d n ω q ∧ Rd_entry_d E E' σ ∧
        ∃ a, M.mem a E' ∧ Cp0_d n ω ζ q g a)
    (equal : ∀ i f q x, Rd_entry_d i f F → Rd_entry_d i q Q' → Rd_entry_d i x L →
      ∃ n a y, M.mem n ω ∧ Fn0_d n ω q ∧ Cp0_d n ω ζ q g a ∧
        Ee_value_d σ a f y ∧ Rd_entry_d x y j) :
    ∃ j' h, Spred_emb_d I ω U D Y P j' ∧ Ew_joint_d ω d B V Q T h ∧
      Ew_equations_d ω d V T U F Q' L j' h := by
  have tw := ZF.h_transitive_l I Z hh
  have map := emb.bounded_l k tn tw
  have ww := map.omega_l k Z hw wn
  have wt := ZF.h_ordinal_l I Z reg.isLimitOrdinal hh wc
  have gw := ZFC.h_function_l C hw reg wc hh wt
    (fn0_function_l k (fg.mono_target_l (tw _ (map.inject.1.output_mem_of_pairMember dz))))
  obtain ⟨uu,fix⟩ := map.fixed_transitive_l Z hw tn cl wn closed tu size
  have ll := map.fixed_line_l Z hw tn wn closed uu fl fix
  have fixed q (qt : M.mem q T) : Rd_entry_d q q σ := by
    obtain_dep ⟨n,nw,fn⟩ := (space q).mp qt
    exact map.fixed_tuple_l Z hw tn cl wn (fun i iw => map.natural_l Z hw tn iw (tn _ wn _ iw))
      nw (fn0_of_function_l k fn)
  have sw := ZF.countable_fseq_l I Z hw (ZF.exists_inclusionInjection Z I (fun _ h => h)) space
  have tt := map.fixed_countable_l Z hw tn cl wn closed sw fixed
  have qq := map.fixed_line_l Z hw tn wn closed tt fq fixed
  have qq' := map.fixed_line_l Z hw tn wn closed tt fq' fixed
  obtain_dep ⟨B',bb,fb',line⟩ := map.line_l Z hw tn wn closed vv fb
  obtain_dep ⟨F',move,ff',row⟩ := map.line_l Z hw tn wn closed vv ff
  have upper : Ew_joint_d ω ζ B' V' Q T g := by
    refine ⟨fg,fun i iw => ?_⟩
    obtain_dep ⟨E,_,ie⟩ := fb.2.1 i iw
    obtain_dep ⟨E',ev,ie'⟩ := fb'.2.1 i iw
    obtain_dep ⟨q,qt,iq⟩ := fq.2.1 i iw
    obtain_dep ⟨n,R,nw,nq,er,hit⟩ := tests i E q ie iq
    obtain rfl := map.inject.1.1.2 _ _ _ er (line i E E' ie ie')
    exact ⟨R,ev,q,qt,ie',iq,n,nw,nq,hit⟩
  have vt : M.TransitiveSet V' := by
    transferₛ from tv via map.delta using [vv] reading Formula.satisfies_isTransitive_iff
  have agree : Ew_equations_d ω ζ V' T U F' Q' L j g := by
    intro i iw
    obtain_dep ⟨f,_,ifi⟩ := ff.2.1 i iw
    obtain_dep ⟨r,rv,ir⟩ := ff'.2.1 i iw
    obtain_dep ⟨q,qt,iq⟩ := fq'.2.1 i iw
    obtain_dep ⟨x,xu,ix⟩ := fl.2.1 i iw
    obtain_dep ⟨n,a,y,nw,nq,qa,⟨v,fv,ay⟩,xy⟩ := equal i f q x ifi iq ix
    obtain rfl := map.inject.1.1.2 _ _ _ fv (row i f r ifi ir)
    obtain ⟨av,yv⟩ := rd_entry_transitive_l vt rv ay
    exact ⟨v,rv,q,qt,x,xu,ir,iq,ix,n,nw,nq,a,av,y,yv,qa,ay,xy⟩
  let φ : Delta0BinarySchema 10 := {
    code := closedₛ .conj (ew_joint_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) .newest)
      (ew_equations_m (.bound 2) (.bound 3) (.bound 5) (.bound 7) (.bound 8) (.bound 9)
        (.bound 10) (.bound 11) (.bound 1) .newest)
    delta0 := deltaₛ .conj (ew_joint_delta_l ..) (ew_equations_delta_l ..) }
  let ρ (d B V F : M.Domain) : Env M 10 := ⟨fun i => [ω,d,B,V,Q,T,U,F,Q',L].get i,fun _ => N⟩
  have sat d B V F u v : φ.toBinarySchema.denote (ρ d B V F) u v ↔
      Ew_joint_d ω d B V Q T v ∧ Ew_equations_d ω d V T U F Q' L u v := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,ew_joint_sat_l Z.1,ew_equations_sat_l Z.1]
    rfl
  obtain_dep ⟨j',h,_,_,low,read⟩ := emb.reflect_map_l C hw reg wc hh tn cl wn closed φ
    (ρ d B V F) (ρ ζ B' V' F') (Fin.cases ww (Fin.cases dz (Fin.cases bb (Fin.cases vv
      (Fin.cases qq (Fin.cases tt (Fin.cases uu (Fin.cases move (Fin.cases qq' (Fin.cases ll
        (fun i => i.elim0))))))))))) tu size yy pp up gw ((sat ..).mpr ⟨upper,agree⟩)
  exact ⟨j',h,low,(sat ..).mp read⟩

end YesMetaZFC.SetTheory.LargeCardinal
