import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportNames

/-! # 将有限个名字同时改写到一个支撑

拉回代表保留每个完整赋值上的原值。因此合并有限列时，不必再给
不同支撑上的等价类选择相容的代表。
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

def Ew_rep_d (d ζ X p n a f : M.Domain) : Prop :=
  M.mem f X ∧ Ep_fun_d d X n f ∧ ∀ e, Fn0_d ζ d e → ∀ s, Cp0_d n ζ d a e s →
    ∀ x, Rd_entry_d s x f → Ew_value_d d ζ p e x

theoremₛ Ew_rep_d.self_l (code : Rd_triple_d p n a f) (fx : M.mem f X)
    (fn : Ep_fun_d d X n f) (ζ : M.Domain) : Ew_rep_d d ζ X p n a f :=
  ⟨fx,fn,fun _ _ s proj _ h => (Ew_value_d.read_l code).mpr ⟨s,proj,h⟩⟩

variable (hw : M.IsOmega ω) (src : Eg_source_d ω d X) (dx : M.mem d X)
include Z hw src dx

theoremₛ Ew_rep_d.refine_l (mw : M.mem m ω) (nw : M.mem n ω)
    (inj : Co_inj0_d m ζ a) (tag : Co_inj0_d n ζ r) (sub : Eg_sub_d (M := M) a r)
    (rep : Ew_rep_d d ζ X p m a f) : ∃ g, Ew_rep_d d ζ X p n r g := by
  have cl := src.closed
  have wx := cl.naturals_l Z hw dx
  obtain_dep ⟨h,fn,comp⟩ := sub.map_l Z inj.1 tag
  have hx := rd_finite_seq_mem_l Z hw cl dx mw
    (fn0_function_l k (fn.mono_target_l (src.transitive _ (wx n nw))))
  obtain_dep ⟨D,dd,sp⟩ := src.space m mw
  obtain_dep ⟨E,_,sq⟩ := src.space n nw
  obtain_dep ⟨B,bx,ran⟩ := cl.exists_l k .range rep.1 rep.1 rep.1
  have old := (rep.2.1.at_l Z.1 sp).retarget_l (C := B) fun s x sx => (ran x).mpr ⟨s,sx⟩
  let φ : Delta0BinarySchema 6 := {
    code := closedₛ eg_pull_at_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
      (.bound 7) (.bound 1) .newest
    delta0 := deltaₛ eg_pull_at_delta_l .. }
  let η : Env M 6 := ⟨fun i => [m,n,d,h,D,f].get i,fun _ => X⟩
  have sat x t : φ.denote η x t ↔ Eg_pull_at_d m n d h D f x t := readₛ eg_pull_at_sat_l Z.1 ..
  obtain_dep ⟨g,gx,new,read⟩ := src.uniform_l Z nw sq bx φ η
    (Fin.cases (wx m mw) (Fin.cases (wx n nw) (Fin.cases dx (Fin.cases hx
      (Fin.cases dd (Fin.cases rep.1 (fun i => i.elim0))))))) (by
      intro t te
      obtain_dep ⟨s,proj⟩ := cp0_exists_l k fn ((sq t).mp te)
      have sd := (sp s).mpr proj.1
      obtain_dep ⟨x,xb,sx⟩ := old.2.1 s sd
      exact ⟨x,xb,(sat x t).mpr ⟨s,sd,proj,sx⟩⟩)
  refine ⟨g,gx,⟨E,sq,new.mono_target_l (src.transitive _ bx)⟩,?_⟩
  intro e fe t rt x tx
  obtain_dep ⟨s,_,proj,sx⟩ := (sat x t).mp (read t x tx)
  exact rep.2.2 e fe s (Cp0_d.assoc_l tag.1 fn comp fe rt proj) x sx

def Ew_covers_d (p r : M.Domain) : Prop :=
  ∀ n a f, Rd_triple_d p n a f → Eg_sub_d (M := M) a r

omit src dx in
/-- 同时容纳所有实参及额外给定的测试支撑。 -/
theoremₛ ew_joint_l {l} (p : Fin l → M.Domain) (nodes : ∀ i, Ew_node_d ω d ζ X (p i))
    (mw : M.mem m ω) (inj : Co_inj0_d m ζ a) :
    ∃ n r, M.mem n ω ∧ Co_inj0_d n ζ r ∧ Eg_sub_d (M := M) a r ∧ ∀ i, Ew_covers_d (p i) r := by
  induction l with
  | zero => exact ⟨m,a,mw,inj,fun i _ e => ⟨i,e⟩,fun i => i.elim0⟩
  | succ l ih =>
    obtain_dep ⟨u,b,g,code,uw,key,_⟩ := nodes 0
    obtain_dep ⟨n,r,nw,tag,ar,tail⟩ := ih (fun i => p i.succ) (fun i => nodes i.succ)
    obtain_dep ⟨t,c,tw,top,bc,rc⟩ := eg_joint_l Z hw uw nw key.1 tag.1
    have head : Ew_covers_d (p 0) c := by
      intro v q f pt
      obtain ⟨rfl,rfl,rfl⟩ := code.unique_l pt
      exact bc
    exact ⟨t,c,tw,top,ar.trans_l rc,Fin.cases head
      (fun i v q f pt => (tail i v q f pt).trans_l rc)⟩

theoremₛ Ew_node_d.represent_l (np : Ew_node_d ω d ζ X p) (nw : M.mem n ω)
    (tag : Co_inj0_d n ζ r) (cov : Ew_covers_d p r) : ∃ f, Ew_rep_d d ζ X p n r f := by
  obtain_dep ⟨m,a,g,code,mw,inj,gx,fn⟩ := np
  exact (Ew_rep_d.self_l code gx fn ζ).refine_l Z hw src dx mw nw inj tag (cov m a g code)

/-- 支撑长度在模型内取，参与一次公式计算的实参数目在模型外取。 -/
theoremₛ ew_common_l {l} (p : Fin l → M.Domain) (nodes : ∀ i, Ew_node_d ω d ζ X (p i)) :
    ∃ n a, M.mem n ω ∧ Co_inj0_d n ζ a ∧ ∃ f : Fin l → M.Domain, ∀ i, Ew_rep_d d ζ X (p i) n a (f i) := by
  obtain_dep ⟨z,empty,zw⟩ := hw.1.1
  have zero : Co_inj0_d z ζ z := ⟨⟨fun _ h => (empty _ h).elim,fun _ h => (empty _ h).elim,
    fun _ h => (empty _ h).elim⟩,fun i h => (empty i h).elim⟩
  obtain_dep ⟨n,r,nw,tag,_,cov⟩ := ew_joint_l Z hw p nodes zw zero
  exact ⟨n,r,nw,tag,Classical.axiomOfChoice fun i => (nodes i).represent_l Z hw src dx nw tag (cov i)⟩

end YesMetaZFC.SetTheory.LargeCardinal
