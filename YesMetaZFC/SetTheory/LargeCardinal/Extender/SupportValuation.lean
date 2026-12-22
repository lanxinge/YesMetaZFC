import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportChoice

/-! # 完整赋值上的有界见证

把实参名字同时拉到一个支撑，按函数图选择见证。失败时给出一个
包含全部实参及其成员的传递界，故有界存在式在大集上确实无解。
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

variable {l : Nat} {ps : Fin l → M.Domain}

def Ew_env_d (d ζ : M.Domain) (ps : Fin l → M.Domain) (e : M.Domain) (η : Env M l) : Prop :=
  ∀ i, Ew_value_d d ζ (ps i) e (η.bound i)

def Ew_true_d (ω d ζ F : M.Domain) (ps : Fin l → M.Domain) (φ : Formula 1 l) : Prop :=
  Ew_big_d ω d ζ F fun e => ∀ η : Env M l, Ew_env_d d ζ ps e η → Formula.satisfies η φ

theoremₛ ew_env_l (k₀ : M.Models KP) (nodes : ∀ i, Ew_node_d ω d ζ X (ps i))
    (fe : Fn0_d ζ d e) : ∃ η : Env M l, Ew_env_d d ζ ps e η := by
  obtain_dep ⟨v,h⟩ := Classical.axiomOfChoice (fun i => (nodes i).value_l k₀ fe)
  exact ⟨⟨v,fun _ => e⟩,fun i => (h i).2.1⟩

theoremₛ Ew_env_d.push_l {η : Env M l} (h : Ew_env_d d ζ ps e η)
    (v : Ew_value_d d ζ q e x) : Ew_env_d d ζ (Fin.cases q ps) e (η.push x) :=
  Fin.cases v h

variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lx : InnerModel.Ja_value_d A β X)
    (dx : M.mem d X) (base : Ew_source_d k ω d ζ X F)
    (nodes : ∀ i, Ew_node_d ω d ζ X (ps i))
include hw ob lx dx base nodes

theoremₛ ew_witness_l {φ : Formula 1 (l+1)} (hd : φ.IsDelta0) (hc : φ.FreeClosed) :
    (∃ T, M.TransitiveSet T ∧ M.mem d T ∧ Ew_big_d ω d ζ F (fun e =>
      ∀ η : Env M l, Ew_env_d d ζ ps e η →
        (∀ i, M.mem (η.bound i) T) ∧ ∀ x, M.mem x T → ¬ Formula.satisfies (η.push x) φ)) ∨
    ∃ q, Ew_node_d ω d ζ X q ∧ Ew_true_d ω d ζ F (Fin.cases q ps) φ := by
  have src := ja_generated_source_l Z hw ob lx dx
  obtain_dep ⟨n,a,nw,inj,f,rep⟩ := ew_common_l Z hw src dx ps nodes
  obtain_dep ⟨D,dd,sp⟩ := src.space n nw
  obtain_dep ⟨U,au⟩ := base.measures.total n a nw inj.1
  have ultra := base.measures.at_l Z.1 au inj.1 sp
  obtain_dep ⟨B,bx,tb,db⟩ := ja_transitive_enclosure_l Z lx dx
  obtain_dep ⟨T,tx,tt,bt,inside⟩ := rd_finite_enclosed_l k src.closed bx tb (List.ofFn f) (by
    intro g h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact ja_transitive_enclosure_l Z lx (rep i).1)
  have dt := bt _ db
  have ft i := inside (f i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
  obtain ⟨ψ,test⟩ := rv_function_eval_l Z.1 φ hd hc
  let ρ : Env M (l+1) := ⟨Fin.cases T f,fun _ => T⟩
  have row {e t} (fe : Fn0_d ζ d e) (comp : Cp0_d n ζ d a e t) (η : Env M l)
      (h : Ew_env_d d ζ ps e η) : (∀ i, M.mem (η.bound i) T) ∧
      ∀ v, ψ.denote ρ v t ↔ Formula.satisfies (η.push v) φ := by
    have out i : Rd_entry_d t (η.bound i) (f i) := by
      obtain_dep ⟨x,_,ix⟩ := ((rep i).2.1.at_l Z.1 sp).2.1 t ((sp t).mpr comp.1)
      exact (nodes i).unique_l k fe ((rep i).2.2 e fe t comp x ix) (h i) ▸ ix
    have val i := (rd_entry_transitive_l tt (ft i) (out i)).2
    refine ⟨val,fun v => (test ρ v t).trans ⟨?_,?_⟩⟩
    · rintro ⟨u,_,read,ok⟩
      have eq : u = η.bound := funext fun i =>
        (fn0_function_l k ((rep i).2.1.at_l Z.1 sp)).1.2 t _ _ (read i) (out i)
      subst u
      exact (Formula.closed_env_l φ hc (ρ := (⟨η.bound,ρ.free⟩ : Env M l).push v) (η := η.push v) rfl).mp ok
    · intro ok
      exact ⟨η.bound,val,out,(Formula.closed_env_l φ hc (ρ := η.push v) (η := (⟨η.bound,ρ.free⟩ : Env M l).push v) rfl).mp ok⟩
  rcases ew_select_l Z ob lx dd tx dt ultra ψ ρ (Fin.cases tx (fun i => (rep i).1)) with
    ⟨P,pu,no⟩ | ⟨P,g,pu,gx,fn,yes⟩
  · refine .inl ⟨T,tt,dt,n,a,U,P,nw,inj,au,pu,?_⟩
    intro e fe t comp tp η h
    exact ⟨(row fe comp η h).1,fun x xt ok => no t tp x xt (((row fe comp η h).2 x).mpr ok)⟩
  · obtain_dep ⟨q,tag⟩ := pc_triple_exists_l k n a g
    refine .inr ⟨q,⟨n,a,g,tag,nw,inj,gx,D,sp,fn.mono_target_l (src.transitive _ tx)⟩,
      n,a,U,P,nw,inj,au,pu,?_⟩
    intro e fe t comp tp σ h
    let η : Env M l := ⟨fun i => σ.bound i.succ,σ.free⟩
    have env : Ew_env_d d ζ ps e η := fun i => h i.succ
    obtain_dep ⟨s,c,entry⟩ := (Ew_value_d.read_l tag).mp (h 0)
    obtain rfl := cp0_unique_l Z.1 inj.1 fe c comp
    have read := ((row fe comp η env).2 _).mp (yes _ tp _ entry)
    exact (Formula.closed_env_l φ hc (funext (Fin.cases rfl (fun _ => rfl)))).mp read

end YesMetaZFC.SetTheory.LargeCardinal
