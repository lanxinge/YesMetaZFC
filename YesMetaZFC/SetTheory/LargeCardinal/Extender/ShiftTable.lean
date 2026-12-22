import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportValuation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBoundedTransfer

/-! # 一个支撑上的整张真值表

把实参全部拉回到同时包含原测试的支撑。每一行只需记录代表函数图
在指定输入上的输出，故转移时可以把所有输出量词都限制在同一集合内。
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
variable {r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

variable {l : Nat} {ps qs : Fin l → M.Domain} {φ : Formula 1 l}

def Ew_table_d (T P : M.Domain) (f : Fin l → M.Domain) (φ : Formula 1 l) : Prop :=
  ∀ t, M.mem t P → ∃ v : Fin l → M.Domain, (∀ i, M.mem (v i) T) ∧
    (∀ i, Rd_entry_d t (v i) (f i)) ∧ Formula.satisfies (⟨v,fun _ => T⟩ : Env M l) φ

theoremₛ Ew_true_d.table_l (hw : M.IsOmega ω) (ob : M.IsOrdinal β)
    (lx : InnerModel.Ja_value_d A β X) (dx : M.mem d X) (base : Ew_source_d k ω d ζ X F)
    (nodes : ∀ i, Ew_node_d ω d ζ X (ps i)) (yes : Ew_true_d ω d ζ F ps φ) :
    ∃ n a P T, M.mem n ω ∧ Co_inj0_d n ζ a ∧ M.mem P X ∧ Eg_hit_d F a P ∧ M.mem T X ∧
      ∃ f : Fin l → M.Domain, (∀ i, Ew_covers_d (ps i) a ∧ Ew_rep_d d ζ X (ps i) n a (f i)) ∧
        Ew_table_d T P f φ := by
  have src := ja_generated_source_l Z hw ob lx dx
  obtain_dep ⟨m,b,U,Q,mw,key,bu,qu,all⟩ := yes
  obtain_dep ⟨n,a,nw,tag,ba,cov⟩ := ew_joint_l Z hw ps nodes mw key
  obtain_dep ⟨V,av⟩ := base.measures.total n a nw tag.1
  obtain_dep ⟨P,pv,hit⟩ := Ew_forces_d.pull_l Z base mw nw key tag ba bu av qu all
  obtain_dep ⟨f,rep⟩ := Classical.axiomOfChoice fun i => (nodes i).represent_l Z hw src dx nw tag (cov i)
  obtain_dep ⟨D,_,sp⟩ := src.space n nw
  obtain_dep ⟨B,bx,tb,_⟩ := ja_transitive_enclosure_l Z lx dx
  obtain_dep ⟨T,tx,tr,_,contain⟩ := rd_finite_enclosed_l k src.closed bx tb (List.ofFn f) (by
    intro g hg
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
    exact ja_transitive_enclosure_l Z lx (rep i).1)
  refine ⟨n,a,P,T,nw,tag,base.inside av pv,⟨V,av,pv⟩,tx,f,fun i => ⟨cov i,rep i⟩,?_⟩
  intro t tp
  have td := (base.measures.at_l Z.1 av tag.1 sp).base.bounds P pv t tp
  obtain_dep ⟨e,fe,ct⟩ := ew_extend_l Z base.nonempty tag ((sp t).mp td)
  obtain_dep ⟨v,val⟩ := Classical.axiomOfChoice fun i => ((rep i).2.1.at_l Z.1 sp).2.1 t td
  have vt i := (rd_entry_transitive_l tr
    (contain (f i) (List.mem_ofFn.mpr ⟨i,rfl⟩)) (val i).2).2
  exact ⟨v,vt,fun i => (val i).2,hit e fe t ct tp _ fun i => (rep i).2.2 e fe t ct _ (val i).2⟩

theoremₛ Ew_table_d.image_l (map : Ra_delta_map_d k X Y π)
    (tt : Rd_entry_d T T' π) (pp : Rd_entry_d P P' π) {f g : Fin l → M.Domain}
    (fg : ∀ i, Rd_entry_d (f i) (g i) π) (hd : φ.IsDelta0) (hc : φ.FreeClosed)
    (tab : Ew_table_d T P f φ) : Ew_table_d T' P' g φ := by
  obtain ⟨ψ,read⟩ := rv_function_eval_l Z.1 φ.weaken (hd.bind_l (fun i => .bound i.succ))
    ((Definitional.Formula.freeClosed_weaken φ).mpr hc)
  let η (T : M.Domain) (f : Fin l → M.Domain) : Env M (l+1) := ⟨Fin.cases T f,fun _ => T⟩
  have sat T f t : Formula.satisfies (((η T f).push T).push t) ψ.code.erase ↔
      ∃ v : Fin l → M.Domain, (∀ i, M.mem (v i) T) ∧ (∀ i, Rd_entry_d t (v i) (f i)) ∧
        Formula.satisfies (⟨v,fun _ => T⟩ : Env M l) φ := by
    have eq := read (η T f) T t
    rw [BinarySchema.denote_iff] at eq
    simp only [Definitional.Formula.weaken,Formula.satisfies_rename] at eq
    exact eq
  have law := map.each_l Z ψ.delta0 ψ.code.closed ((η T f).push T) ((η T' g).push T')
    (Fin.cases tt (Fin.cases tt fg)) pp
  exact fun t tp => (sat _ _ _).mp (law.mp (fun u up => (sat _ _ _).mpr (tab u up)) t tp)

end YesMetaZFC.SetTheory.LargeCardinal
