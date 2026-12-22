import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportConstant

/-! # 零次商的共尾嵌入

常值名字在每个完整赋值上都读出原参数。任意名字的代表函数的值域
仍在源层中，故每个商元素都属于一个常值像。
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

variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lx : InnerModel.Ja_value_d A β X)
    (dx : M.mem d X) (base : Ew_source_d k ω d ζ X F)
include hw ob lx dx base
variable (raw : Ew_raw_d ω d ζ X F G R) (col : Wc_map_d G R Y J)
include raw col
variable (diag : Ew_diag_d d ζ J j)
include diag

theoremₛ Ew_raw_d.test_l (px : Rd_entry_d p x J) (uy : Rd_entry_d u y j) :
    M.mem x y ↔ Ew_big_d ω d ζ F (fun e => ∀ v, Ew_value_d d ζ p e v → M.mem v u) := by
  obtain_dep ⟨q,qy,cq⟩ := diag uy
  have nq := (raw.node _).mp (col.function.bound_l qy).1
  rw [raw.member_l Z hw ob lx dx base col px qy,ew_cmp_iff_l]
  exact ⟨fun yes => yes.mono_l fun e fe h v pv => h v u pv (cq e fe),
    fun yes => yes.mono_l fun e fe h v w pv qw => nq.unique_l k fe (cq e fe) qw ▸ h v pv⟩

theoremₛ Ew_raw_d.apply_l (px : Rd_entry_d p x J) (qy : Rd_entry_d q y J)
    (fg : Rd_entry_d f g j)
    (at' : Ew_big_d ω d ζ F (fun e => ∀ u v,
      Ew_value_d d ζ p e u → Ew_value_d d ζ q e v → Rd_entry_d u v f)) :
    Rd_entry_d x y g := by
  obtain_dep ⟨r,rg,cr⟩ := diag fg
  let ps : Fin 3 → M.Domain := Fin.cases p (Fin.cases q (fun _ => r))
  let η : Env M 3 := ⟨Fin.cases x (Fin.cases y (fun _ => g)),fun _ => g⟩
  have val : ∀ i, Rd_entry_d (ps i) (η.bound i) J := Fin.cases px (Fin.cases qy (fun _ => rg))
  let φ : Formula 1 3 := rd_entry0_m .newest (.bound 1) (.bound 2)
  have read (ρ : Env M 3) : Formula.satisfies ρ φ ↔ Rd_entry_d (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) :=
    rd_entry0_sat_l Z.1 ..
  apply (read η).mp
  apply (raw.los_l Z hw ob lx dx base col val (φ := φ) (rd_entry0_delta_l ..)
    (by simp -implicitDefEqProofs [φ])).mpr
  refine at'.mono_l fun e fe yes ρ env => (read ρ).mpr ?_
  have nr := (raw.node _).mp (col.function.bound_l rg).1
  exact nr.unique_l k fe (cr e fe) (env 2) ▸ yes _ _ (env 0) (env 1)

omit diag in
theoremₛ Ew_raw_d.embedding_l :
    ∃ j, Ew_diag_d d ζ J j ∧ Ra_delta_map_d k X Y j ∧ Ra_cofinal_d Y j := by
  obtain_dep ⟨j,inj,diag⟩ := raw.diagonal_l Z hw ob lx dx base col
  refine ⟨j,diag,⟨inj,?_⟩,?_⟩
  · intro l φ hd hc ρ η val
    obtain_dep ⟨ps,names⟩ := Classical.axiomOfChoice (fun i => diag (val i))
    have agree := raw.agree_l Z hw ob lx dx base col (ps := ps) (η := η) (fun i => (names i).1) hd hc
    obtain_dep ⟨e,fe,sat⟩ := Ew_big_d.point_l Z base agree
    exact (sat ρ (fun i => (names i).2 e fe)).symm
  · intro x xy
    obtain_dep ⟨p,pg,px⟩ := col.onto x xy
    obtain_dep ⟨n,a,f,tag,_,_,fx,_⟩ := (raw.node p).mp pg
    obtain_dep ⟨U,ux,ran⟩ := (ja_value_closed_l K ob lx).1.exists_l k .range fx fx fx
    obtain_dep ⟨V,_,uv⟩ := inj.1.2.2 U ux
    refine ⟨U,V,uv,(raw.test_l Z hw ob lx dx base col diag px uv).mpr
      (base.all_l Z hw fun _ _ v pv => ?_)⟩
    obtain_dep ⟨t,_,tv⟩ := (Ew_value_d.read_l tag).mp pv
    exact (ran v).mpr ⟨t,tv⟩

end YesMetaZFC.SetTheory.LargeCardinal
