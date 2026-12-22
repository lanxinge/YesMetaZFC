import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportEmbedding
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCardinalTrace

/-! # 零次商中任意名字的基数判据

先在常值界上截取基数谓词，再以同一界中的隶属检验代表函数的取值。
反向只需手中的一份降阶单射，无需在商中另取整表。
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
variable {J' r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lx : InnerModel.Ja_value_d A β X)
    (dx : M.mem d X) (base : Ew_source_d k ω d ζ X F)
include hw ob lx dx base
variable (raw : Ew_raw_d ω d ζ X F G R) (col : Wc_map_d G R Y J)
include raw col

theoremₛ Ew_raw_d.cardinal_test_l (acc : Ra_acceptable_d k A β)
    (px : Rd_entry_d p x J) (card : Ra_card_d x Y) :
    Ew_big_d ω d ζ F (fun e => ∀ y, Ew_value_d d ζ p e y → Ra_card_d y X) := by
  obtain_dep ⟨j,diag,emb,co⟩ := raw.embedding_l Z hw ob lx dx base col
  obtain_dep ⟨C,src⟩ := ra_card_set_l Z X
  obtain_dep ⟨D,dst⟩ := ra_card_set_l Z Y
  have fin := emb.card_set_l Z hw ob lx acc src col.transitive co dst
  obtain_dep ⟨T,U,tu,xu⟩ := co x card.1
  obtain_dep ⟨P,cut⟩ := ra_cut_exists_l k C T
  have tx := emb.inject.1.input_mem_of_pairMember tu
  have pi := (src.closed_l Z hw ob lx acc).2 T tx P cut
  obtain_dep ⟨Q,_,pq⟩ := emb.inject.1.2.2 P pi
  obtain_dep ⟨r,rq,rp⟩ := diag pq
  have xq := (fin.cut tu pq cut).2 x xu ((dst x).mpr card)
  have hit := (raw.member_l Z hw ob lx dx base col px rq).mp xq
  exact ((ew_cmp_iff_l false).mp hit).mono_l fun e fe ok y py =>
    (src y).mp (cut.1 y (ok _ _ py (rp e fe))).2

/-- 有界真值已足以把反例单射读回源端，因而这一方向无需源可接受。 -/
theoremₛ Ew_raw_d.cardinal_of_test_l (px : Rd_entry_d p x J)
    (big : Ew_big_d ω d ζ F (fun e => ∀ y, Ew_value_d d ζ p e y → Ra_card_d y X)) :
    Ra_card_d x Y := by
  have xy := (col.function.bound_l px).2
  have np := (raw.node _).mp (col.function.bound_l px).1
  refine ⟨xy,?_,?_⟩
  · let η : Env M 1 := ⟨fun _ => x,fun _ => x⟩
    apply (KP.ord0_sat_l k η .newest).mp
    apply (raw.los_l Z hw ob lx dx base col (ps := fun _ => p) (η := η) (fun _ => px)
      (KP.ord0_delta_l _) (by simp -implicitDefEqProofs)).mpr
    exact big.mono_l fun _ _ h ρ env => (KP.ord0_sat_l k ρ .newest).mpr (h _ (env 0)).2.1
  · rintro i ix ⟨f,fy,inj⟩
    obtain_dep ⟨q,qg,qi⟩ := col.onto i (col.transitive _ xy i ix)
    obtain_dep ⟨r,rg,rf⟩ := col.onto f fy
    let φ : Formula 1 3 := .conj (.mem (.bound 1) .newest) (co_inj0_m .newest (.bound 1) (.bound 2))
    let η (x i f : M.Domain) : Env M 3 := ⟨Fin.cases x (Fin.cases i (fun _ => f)),fun _ => X⟩
    let ps : Fin 3 → M.Domain := Fin.cases p (Fin.cases q (fun _ => r))
    have read x i f : Formula.satisfies (η x i f) φ ↔ M.mem i x ∧ Co_inj0_d x i f := by
      simp only [φ,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,co_inj0_sat_l Z.1]
      rfl
    have hd : φ.IsDelta0 := .conj (.mem ..) (co_inj0_delta_l ..)
    have bad := (raw.los_l Z hw ob lx dx base col (ps := ps) (η := η x i f)
      (Fin.cases px (Fin.cases qi (fun _ => rf))) hd
      (by simp -implicitDefEqProofs [φ,Definitional.Formula.FreeClosed])).mp ((read x i f).mpr ⟨ix,inj⟩)
    obtain_dep ⟨e,fe,card,hit⟩ := big.compatible_l Z base hw bad
    obtain_dep ⟨y,_,py,_⟩ := np.value_l k fe
    obtain_dep ⟨u,_,qu,_⟩ := ((raw.node _).mp qg).value_l k fe
    obtain_dep ⟨g,gx,rg',_⟩ := ((raw.node _).mp rg).value_l k fe
    have env : Ew_env_d d ζ ps e (η y u g) := Fin.cases py (Fin.cases qu (fun _ => rg'))
    obtain ⟨uy,gi⟩ := (read y u g).mp (hit _ env)
    exact (card _ py).2.2 u uy ⟨g,gx,gi⟩

theoremₛ Ew_raw_d.cardinal_iff_l (acc : Ra_acceptable_d k A β) (px : Rd_entry_d p x J) :
    Ra_card_d x Y ↔ Ew_big_d ω d ζ F (fun e => ∀ y, Ew_value_d d ζ p e y → Ra_card_d y X) :=
  ⟨raw.cardinal_test_l Z hw ob lx dx base col acc px,raw.cardinal_of_test_l Z hw ob lx dx base col px⟩

end YesMetaZFC.SetTheory.LargeCardinal
