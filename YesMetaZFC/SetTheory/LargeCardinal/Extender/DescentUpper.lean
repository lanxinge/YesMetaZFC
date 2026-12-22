import YesMetaZFC.SetTheory.LargeCardinal.Extender.DescentPullback
import YesMetaZFC.SetTheory.LargeCardinal.Extender.DescentRecovery
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ShiftPreimage
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ShiftQuotient

/-! # 上方原始商之间的下降列回拉

支撑在 ζ 以下保持不动。由两站的低表交换性获得正测试搬运，
再由两次函数求值得到等价类满射。两商同时良基或同时不良基。
预先指定的下降列能按原名字逐项拉回。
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
variable {N₀ R₀ B₀ B₁ L₁ π₀ F₀ σ₀ L₀ D₁ j₁ σ₁ J' r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

open Ideal

structure Ew_upper_d (l : M.Models KP) (ω d₀ d ζ X₀ F₀ G₀ R₀ X F G R f s T : M.Domain) : Prop where
  source : Ew_source_d l ω d₀ ζ X₀ F₀
  normal : En_source_d ω d₀ ζ X₀ F₀
  raw : Ew_raw_d ω d₀ ζ X₀ F₀ G₀ R₀
  support : Co_inj0_d ζ ζ s
  fixed : ∀ i, M.mem i ζ → Rd_entry_d i i s
  motion : Ew_motion_d ζ ζ d f s G₀ G T
  edges : ∀ p q u v, Rd_entry_d p u T → Rd_entry_d q v T → (Rd_entry_d p q R₀ ↔ Rd_entry_d u v R)
  onto : Ew_onto_d ω d ζ F G T
  well_founded : Wf_rel_d G₀ R₀ ↔ Wf_rel_d G R
  common : ∀ {Y J u}, Wc_map_d G R Y J → Ew_diag_d d ζ J u → Ra_delta_map_d l X Y u →
    ∃ J₀ u₀, Wc_map_d G₀ R₀ Y J₀ ∧ Cp0_d G₀ G Y T J J₀ ∧
      Ew_diag_d d₀ ζ J₀ u₀ ∧ Cp0_d X₀ X Y f u u₀
  pull : ∀ L, Fn0_d ω G L → Wf_desc_d R L →
    (∀ i p n a h, Rd_entry_d i p L → Rd_triple_d p n a h → ∃ u, Rd_entry_d u h f) →
    ∃ K', Fn0_d ω G₀ K' ∧ Wf_desc_d R₀ K' ∧
      ∀ i p q, Rd_entry_d i p K' → Rd_entry_d i q L → Rd_entry_d p q T

variable (hw : M.IsOmega ω) (seq : Fseq_space_d I ω ζ S)
    (lowSrc : Eg_source_d ω d V) (map : Ra_delta_map_d k V W π)
    (dz : Rd_entry_d d ζ π) (trace : Eg_trace_d ω d ζ V π F)
    (oa : M.IsOrdinal β) (ly : InnerModel.Ja_value_d A β X)
    (station : Ew_station_d k ω μ W₀ B L U j N A σ b V d W π ζ S F P i H₀ N₀ A₀ σ₀ τ b₀ V₀ d₀ g π₀ F₀)
    (ext : Ew_restored_d k ω A X V₀ d₀ d g X₀ B₀ f)
    (base : Ew_source_d k ω d ζ X F) (raw : Ew_raw_d ω d ζ X F G R)
include hw seq lowSrc map dz trace oa ly station ext base raw

theoremₛ Ew_station_d.upper_l :
    ∃ G₀ R₀ s T, Ew_upper_d k ω d₀ d ζ X₀ F₀ G₀ R₀ X F G R f s T := by
  have ne : ∃ x, M.mem x d₀ := by
    apply Classical.byContradiction
    intro no
    have zero : Num_d 0 d₀ := fun x h => no ⟨x,h⟩
    have empty : Num_d 0 d := by
      transferₛ from zero via station.map.delta using [station.index,num0_delta_l,
        num0_closed_l 0 (.bound 0 : Term 1) rfl] reading num0_sat_l
    obtain_dep ⟨x,xd⟩ := base.nonempty
    exact empty x xd
  have dd := ((ext.restriction.2 _ _).mp station.index).2
  have dst := ja_generated_source_l Z hw oa ly (ext.map.inject.1.output_mem_of_pairMember dd)
  have dx := ext.agree.sub _ ext.agree.index
  obtain_dep ⟨β',ob,lx⟩ := ext.level
  have src := ja_generated_source_l Z hw ob lx dx
  have old := station.family.direct_l Z hw station.limit.1 station.level ne
    station.early_map station.early_index seq
  have small := station.family.supports_l Z hw station.limit.1 station.level ne
    ext.agree src.closed station.early_map station.early_index seq
  have normal := station.family.normal_l Z hw station.limit.1 station.level ext.agree
    src.closed station.early_map station.early_index seq
  obtain_dep ⟨s,inj,fix,low⟩ := ew_fixed_push_l Z (ζ := ζ) (F := F₀) (F' := F) (π := g) (ω := ω)
    (fun n nw a ha x y xy h => ⟨y,(station.tests n nw a ha x y xy).mp h,fun _ h => h⟩)
  have push := low.extend_l k old.inside ext.restriction
  obtain_dep ⟨G₀,R₀,raw₀⟩ := ew_raw_l Z hw d₀ ζ X₀ F₀
  obtain_dep ⟨T,motion⟩ := raw₀.motion_l Z hw ob lx ext.map dd (fun _ h => h) inj raw dst
  have edge {p q u v} (pu : Rd_entry_d p u T) (qv : Rd_entry_d q v T) :=
    motion.edge_iff_l Z hw ob lx small ext.map dd (fun _ h => h) inj push raw₀ raw base pu qv
  have onto := motion.onto_l Z hw ob lx small ext.map dd dst.transitive inj fix push raw₀ raw base
    ext.generates lowSrc map dz trace
  have iff' := onto.wf_iff_l Z hw base raw motion.1 (fun _ _ _ _ => edge)
  refine ⟨G₀,R₀,s,T,small,normal,raw₀,inj,fix,motion,fun _ _ _ _ => edge,onto,iff',?_,?_⟩
  · intro Y J u col diag emb
    exact onto.common_l Z hw base raw (fun _ _ _ _ => edge) oa ly src ne ext.map dd raw₀ motion col diag emb
  intro L line desc hit
  obtain_dep ⟨K',fk,law⟩ := motion.line_l Z hw src dst.transitive ext.map dd inj fix raw₀ raw line hit
  refine ⟨K',fk,?_,law⟩
  intro i j p q step ip jq
  obtain_dep ⟨u,_,iu⟩ := line.2.1 i (fk.bound_l ip).1
  obtain_dep ⟨v,_,jv⟩ := line.2.1 j (fk.bound_l jq).1
  exact (edge (law j q v jq jv) (law i p u ip iu)).mpr (desc i j u v step iu jv)

end YesMetaZFC.SetTheory.LargeCardinal
