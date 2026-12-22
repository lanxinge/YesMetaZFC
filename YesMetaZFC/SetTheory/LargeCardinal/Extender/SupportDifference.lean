import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportValuation

/-! # 商前名字的外延性

在共同支撑上检验差集。若差集在大集上非空，直接选出一个只属于
左侧的名字。这样坍塌前已经能用全部前驱判定包含关系。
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

def Ew_sub_d (ω d ζ F p q : M.Domain) : Prop :=
  Ew_big_d ω d ζ F fun e => ∀ x y, Ew_value_d d ζ p e x → Ew_value_d d ζ q e y →
    M.MemberSubset x y

theoremₛ Ew_cmp_d.symm_l (h : Ew_cmp_d true ω d ζ F p q) :
    Ew_cmp_d true ω d ζ F q p := by
  apply (ew_cmp_iff_l true).mpr
  exact ((ew_cmp_iff_l true).mp h).mono_l fun _ _ eq y x vy vx => Eq.symm (eq x y vx vy)

theoremₛ Ew_node_d.left_l (np : Ew_node_d ω d ζ X p)
    (eq : Ew_cmp_d true ω d ζ F p r) (base : Ew_source_d k ω d ζ X F) (hw : M.IsOmega ω)
    (h : Ew_cmp_d false ω d ζ F p q) : Ew_cmp_d false ω d ζ F r q := by
  apply (ew_cmp_iff_l false).mpr
  have both := ((ew_cmp_iff_l true).mp eq).and_l Z base hw ((ew_cmp_iff_l false).mp h)
  refine both.mono_l fun e fe hit x y rx qy => ?_
  obtain_dep ⟨z,_,pz,_⟩ := np.value_l k fe
  exact hit.1 z x pz rx ▸ hit.2 z y pz qy

theoremₛ Ew_sub_d.predecessor_l (sub : Ew_sub_d ω d ζ F p q)
    (base : Ew_source_d k ω d ζ X F) (hw : M.IsOmega ω) (np : Ew_node_d ω d ζ X p)
    (h : Ew_cmp_d false ω d ζ F r p) : Ew_cmp_d false ω d ζ F r q := by
  apply (ew_cmp_iff_l false).mpr
  refine (Ew_big_d.and_l Z base hw sub ((ew_cmp_iff_l false).mp h)).mono_l ?_
  intro e fe both z y rz qy
  obtain_dep ⟨x,_,px,_⟩ := np.value_l k fe
  exact both.1 x y px qy z (both.2 z x rz px)

variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lx : InnerModel.Ja_value_d A β X)
    (dx : M.mem d X) (base : Ew_source_d k ω d ζ X F)
include hw ob lx dx base

theoremₛ ew_sub_iff_l (np : Ew_node_d ω d ζ X p) (nq : Ew_node_d ω d ζ X q) :
    Ew_sub_d ω d ζ F p q ↔ ∀ r, Ew_node_d ω d ζ X r →
      Ew_cmp_d false ω d ζ F r p → Ew_cmp_d false ω d ζ F r q := by
  refine ⟨fun h _ _ => h.predecessor_l Z base hw np,fun imp => ?_⟩
  let ps : Fin 2 → M.Domain := Fin.cases p (fun _ => q)
  have nodes : ∀ i, Ew_node_d ω d ζ X (ps i) := Fin.cases np (fun _ => nq)
  let φ : Formula 1 3 := .conj (.mem .newest (.bound 1)) (.neg (.mem .newest (.bound 2)))
  let η (x y : M.Domain) : Env M 2 := ⟨Fin.cases x (fun _ => y),fun _ => x⟩
  have env {e x y} (px : Ew_value_d d ζ p e x) (qy : Ew_value_d d ζ q e y) :
      Ew_env_d d ζ ps e (η x y) := Fin.cases px (fun _ => qy)
  have read (x y z : M.Domain) :
      Formula.satisfies ((η x y).push z) φ ↔ M.mem z x ∧ ¬ M.mem z y := by
    simp only [φ,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,Formula.satisfies_neg_iff]
    rfl
  rcases ew_witness_l Z hw ob lx dx base nodes (φ := φ)
      (.conj (.mem ..) (.neg (.mem ..))) ⟨⟨rfl,rfl⟩,rfl,rfl⟩ with
      ⟨T,tr,_,miss⟩ | ⟨r,nr,yes⟩
  · refine miss.mono_l fun _ _ no x y px qy z zx => Classical.byContradiction fun zy => ?_
    obtain ⟨inside,empty⟩ := no (η x y) (env px qy)
    exact empty z (tr x (inside 0) z zx) ((read x y z).mpr ⟨zx,zy⟩)
  · have left : Ew_cmp_d false ω d ζ F r p := by
      apply (ew_cmp_iff_l false).mpr
      refine Ew_big_d.mono_l yes fun e fe sat z x rz px => ?_
      obtain_dep ⟨y,_,qy,_⟩ := nq.value_l k fe
      exact ((read x y z).mp (sat _ ((env px qy).push_l rz))).1
    obtain_dep ⟨e,fe,sat,mem⟩ :=
      Ew_big_d.compatible_l Z base hw yes ((ew_cmp_iff_l false).mp (imp r nr left))
    obtain_dep ⟨x,_,px,_⟩ := np.value_l k fe
    obtain_dep ⟨y,_,qy,_⟩ := nq.value_l k fe
    obtain_dep ⟨z,_,rz,_⟩ := nr.value_l k fe
    exact (((read x y z).mp (sat _ ((env px qy).push_l rz))).2 (mem z y rz qy)).elim

theoremₛ ew_ext_l (np : Ew_node_d ω d ζ X p) (nq : Ew_node_d ω d ζ X q)
    (same : ∀ r, Ew_node_d ω d ζ X r →
      (Ew_cmp_d false ω d ζ F r p ↔ Ew_cmp_d false ω d ζ F r q)) : Ew_cmp_d true ω d ζ F p q := by
  have a := (ew_sub_iff_l Z hw ob lx dx base np nq).mpr fun r nr => (same r nr).mp
  have b := (ew_sub_iff_l Z hw ob lx dx base nq np).mpr fun r nr => (same r nr).mpr
  apply (ew_cmp_iff_l true).mpr
  exact (Ew_big_d.and_l Z base hw a b).mono_l fun _ _ h x y px qy =>
    Z.1.eq_of_same_members x y fun z => ⟨h.1 x y px qy z,h.2 y x qy px z⟩

end YesMetaZFC.SetTheory.LargeCardinal
