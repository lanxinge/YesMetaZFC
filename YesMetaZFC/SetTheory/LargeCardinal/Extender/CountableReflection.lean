import YesMetaZFC.SetTheory.LargeCardinal.Extender.CountablePositions
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaReflection

/-! # 一次反射可数多个有限位置测试

行 i 的资料仅为一个位置串 q 和一个源内测试集 E。
把两张表的值域当作量词界，惟一需要反射的无界见证是共同赋值。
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
variable {α β η χ μ m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

set_predicate Ew_joint_d / ew_joint_m (ω d B D Q T g) in M :=
  ⟪Fn0_d(ω,d,g) ∧ ∀ i ∈ ω, ∃ E ∈ D, ∃ q ∈ T,
    rd_entry0_sat_l(i,E,B) ∧ rd_entry0_sat_l(i,q,Q) ∧
    ∃ n ∈ ω, Fn0_d(n,ω,q) ∧ ∃ t ∈ E, Cp0_d(n,ω,d,q,g,t)⟫

theoremₛ ew_joint_delta_l {l} (ω d B D Q T g : Term l) :
    (ew_joint_m ω d B D Q T g).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.existsMem _ (.existsMem _
    (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..)
      (.existsMem _ (.conj (fn0_delta_l ..) (.existsMem _ (cp0_delta_l ..)))))))))

variable (hw : M.IsOmega ω) (tn : M.TransitiveSet N) (tw : M.TransitiveSet W)
    (cl : Rd_closed_d N) (wn : M.mem ω N) (emb : Spred_s1_emb_d I N H W H' σ)
    (dz : Rd_entry_d d ζ σ)
include hw tn tw cl wn emb dz

theoremₛ ew_reflect_l (bn : M.mem B N) (qn : M.mem Q N) (fb : Fn0_d ω V B)
    (fq : Fn0_d ω S Q) (fw : M.mem f W) (ff : Fn0_d ω ζ f)
    (upper : ∀ i E q, Rd_entry_d i E B → Rd_entry_d i q Q →
      ∃ n E', M.mem n ω ∧ Fn0_d n ω q ∧ Rd_entry_d E E' σ ∧
        ∃ a, M.mem a E' ∧ Cp0_d n ω ζ q f a) :
    ∃ g, M.mem g N ∧ Fn0_d ω d g ∧ ∀ i E q, Rd_entry_d i E B → Rd_entry_d i q Q →
      ∃ n, Fn0_d n ω q ∧ ∃ t, M.mem t E ∧ Cp0_d n ω d q g t := by
  have map := emb.bounded_l k tn tw
  have ww := map.omega_l k Z hw wn
  obtain_dep ⟨D,dn,db⟩ := cl.exists_l k .range bn bn bn
  obtain_dep ⟨T,tt,tq⟩ := cl.exists_l k .range qn qn qn
  obtain_dep ⟨D',_,dd⟩ := map.inject.1.2.2 D dn
  obtain_dep ⟨T',_,ts⟩ := map.inject.1.2.2 T tt
  obtain_dep ⟨B',_,bb⟩ := map.inject.1.2.2 B bn
  obtain_dep ⟨Q',_,qq⟩ := map.inject.1.2.2 Q qn
  have up : Ew_joint_d ω ζ B' D' Q' T' f := by
    refine ⟨ff,fun i iw => ?_⟩
    obtain_dep ⟨E,_,ie⟩ := fb.2.1 i iw
    obtain_dep ⟨q,_,iq⟩ := fq.2.1 i iw
    obtain_dep ⟨n,E',nw,nq,ee,hit⟩ := upper i E q ie iq
    have ed := (db E).mpr ⟨i,ie⟩
    have qt := (tq q).mpr ⟨i,iq⟩
    have ii := map.natural_l Z hw tn iw (tn ω wn _ iw)
    obtain_dep ⟨m,mw,fin⟩ := ec_finite_bound_l Z hw nw nq
    have fixed := map.positions_l Z hw tn (tn _ wn) nw mw (tn _ tt _ qt) fin
    refine ⟨E',?_,q,?_,?_,?_,n,nw,nq,hit⟩
    · transferₛ from ed via map.delta using [ee,dd] reading Formula.satisfies_mem_iff
    · transferₛ from qt via map.delta using [fixed,ts] reading Formula.satisfies_mem_iff
    · transferₛ from ie via map.delta using [ii,ee,bb,rd_entry0_delta_l] reading rd_entry0_sat_l
    · transferₛ from iq via map.delta using [ii,fixed,qq,rd_entry0_delta_l] reading rd_entry0_sat_l
  let φ : Delta0UnarySchema 6 := {
    code := closedₛ ew_joint_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest
    delta0 := deltaₛ ew_joint_delta_l .. }
  let ρ (d B D Q T : M.Domain) : Env M 6 := ⟨fun i => [ω,d,B,D,Q,T].get i,fun _ => N⟩
  have sat d B D Q T g : φ.denote (ρ d B D Q T) g ↔ Ew_joint_d ω d B D Q T g :=
    readₛ ew_joint_sat_l Z.1 ..
  have law := emb.exists_l k tn tw φ (ρ d B D Q T) (ρ ζ B' D' Q' T')
    (Fin.cases ww (Fin.cases dz (Fin.cases bb (Fin.cases dd (Fin.cases qq (Fin.cases ts
      (fun i => i.elim0)))))))
  obtain_dep ⟨g,gn,val⟩ := law.mpr ⟨f,fw,(sat ..).mpr up⟩
  obtain ⟨fg,all⟩ := (sat ..).mp val
  refine ⟨g,gn,fg,fun i E q ie iq => ?_⟩
  obtain_dep ⟨U,_,r,_,iu,ir,n,_,nr,hit⟩ := all i (fb.bound_l ie).1
  obtain rfl := (fn0_function_l k fb).1.2 i E U ie iu
  obtain rfl := (fn0_function_l k fq).1.2 i q r iq ir
  exact ⟨n,nr,hit⟩

end YesMetaZFC.SetTheory.LargeCardinal
