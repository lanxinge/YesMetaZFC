import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDiagramEncoding

/-! # 无可数闭性时反射可数模型对

附加公式在上方传递结构中求值，见证资料则由有界式核验。
反射产生一个可能不同的编码。它属于壳内可数的传递集，故上推时自身不动。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c c' π j' t' R S T ν : M.Domain}
variable {C Y Y' κ ξ θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ γ' τ ρ : M.Domain}

variable {a' b' c₀ u' v' w' x' y' z' z v w q' m n : M.Domain}
variable {F' Y₀ B' P' C' A' W₀ V' X₀ K' D₀ B₀ a₀ Z₀ Z₁ : M.Domain}
variable {δ e q₀ B₁ C₁ h₁ T₀ X₁ Y₁ Z₂ S' D₁ S₀ V₀ N₀ : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (tn : M.TransitiveSet N) (tw : M.TransitiveSet W)
    (wn : M.mem ω N) (emb : Spred_emb_d I ω N H W H' σ)
include hw tn tw wn emb

theoremₛ Rdg_witness_d.reflect_l
    (yy : Rd_entry_d Y Y' σ) (pp : Rd_entry_d P P' σ) (dz : Rd_entry_d d ζ σ)
    (dd : Rd_entry_d D D' σ) (bb : Rd_entry_d B B' σ)
    (rr : Rd_entry_d R R' σ) (ss : Rd_entry_d S S' σ) (vv : Rd_entry_d V V' σ)
    {φ : Formula 1 1} (hc : φ.FreeClosed) (good : Rh_holds_d W e φ)
    (gw : M.mem G W) (high : Rdg_witness_d k ω Y' P' ζ D' B' R' S' V' e G) :
    ∃ N₀ e X A U Q T δ p j E s, Rdg_small_d k ω N₀ e X A U Q T δ p ∧ Rh_holds_d W e φ ∧
      Spred_emb_d I ω X A Y P j ∧ Rd_entry_d δ d j ∧ Rdg_copy_d ω U Q E D B R S T V j s := by
  let ψ : Delta0BinarySchema 9 := {
    code := closedₛ rdg_witness_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
      (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 1) .newest
    delta0 := deltaₛ rdg_witness_delta_l .. }
  let η (y a d u b r s v : M.Domain) : Env M 9 :=
    ⟨fun i => [ω,y,a,d,u,b,r,s,v].get i,fun _ => N⟩
  have sat y a d u b r s v z t :
      ψ.denote (η y a d u b r s v) z t ↔ Rdg_witness_d k ω y a d u b r s v z t :=
    readₛ rdg_witness_sat_l k ..
  have map := (spred_s1_of_emb_l I Z hw emb).bounded_l k tn tw
  have ww := map.omega_l k Z hw wn
  obtain_dep ⟨q,L,_,ln,low,z,qz,holds⟩ := Spred_emb_d.find_l Z hw tn tw emb ψ (η Y P d D B R S V)
    (η Y' P' ζ D' B' R' S' V') (Fin.cases ww (Fin.cases yy (Fin.cases pp (Fin.cases dz
      (Fin.cases dd (Fin.cases bb (Fin.cases rr (Fin.cases ss (Fin.cases vv (fun i => i.elim0))))))))))
    hc good gw ((sat ..).mpr high)
  obtain_dep ⟨N₀,nl,i,il,tr,inj,qn,X,_,A,_,U,_,Q,_,T,_,δ,_,p,_,code,tx,dt,α,_,F,_,hist,
    _,_,j,_,s,_,E,_,chart,step,copy⟩ := (sat ..).mp low
  have fix := map.internal_fixed_l Z hw tn wn (tn _ ln _ nl) tr (tn _ ln _ il) inj
  have eq := map.inject.1.1.2 q z q qz (fix.2 q qn)
  subst z
  have lev : Ra_level_d Q U := ⟨α,hist.1,(ra_history_sound_l Z hist).1⟩
  exact ⟨N₀,q,X,A,U,Q,T,δ,p,j,E,s,⟨tr,⟨i,(co_inj0_iff_l k).mp inj⟩,qn,code,tx,lev,dt⟩,
    holds,chart.read_l Z hw,step,copy⟩

end YesMetaZFC.SetTheory.InnerModel
