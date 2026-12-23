import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.InternalGraph
import YesMetaZFC.SetTheory.LargeCardinal.Extender.FragmentNumber

/-! # 从实际的被动行读取整张限制表
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X d x a r A n z H D F p α L T U ξ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 给定层内的测度图，把指定长度下对 H 中测试的所有肯定回答收为一张表。
只用层内有界分离，支撑和测度由包含图的传递集同时界定。 -/
theoremₛ eg_layer_piece_l (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d A α X)
    (wx : M.mem ω X) (rx : M.mem r X) (fx : M.mem F X) (hx : M.mem H X) :
    ∃ T, M.mem T X ∧ Eg_piece_d ω r F H T := by
  haveₛ⟨U,ux,tu,fu⟩ := ja_transitive_enclosure_l Z lx fx
  haveₛ⟨D,dx,prod⟩ := ja_prod_l k (ja_value_closed_l K oa lx).1 ux hx
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ set! (p ω r U H F) ⟪∃ n ∈ ω, ∃ a ∈ U, ⌜co_inj0_m⌝ₚ(n,r,a) ∧
      ∃ x ∈ H, ⌜kpair0_m⌝ₚ(p,a,x) ∧ ∃ z ∈ U, ⌜rd_entry0_m⌝ₚ(a,z,F) ∧ x ∈ z⟫
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (co_inj0_delta_l ..)
      (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..))))))) }
  let ξ := envₛ[ω,r,U,H,F]
  have sat p : φ.toUnarySchema.denote ξ p ↔
      ∃ n, M.mem n ω ∧ ∃ a, M.mem a U ∧ Co_inj0_d n r a ∧
        ∃ x, M.mem x H ∧ KPair_d M p a x ∧ ∃ z, M.mem z U ∧ Rd_entry_d a z F ∧ M.mem x z := by
    simp only [schema_read,φ,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      co_inj0_sat_l Z.1,kpair0_sat_l Z.1,rd_entry0_sat_l Z.1,Formula.satisfies_mem_iff]
    rfl
  haveₛ⟨T,tx,read⟩ := ja_separation_l Z oa lx dx φ ξ (by rowₛ)
  refine ⟨T,tx,fun p => (read _).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,yes⟩
    haveₛ⟨n,nw,a,_,inj,x,xh,tag,z,_,az,xz⟩ := (sat _).mp yes
    exact ⟨n,nw,a,inj,x,xh,tag,z,az,xz⟩
  rintro ⟨n,nw,a,inj,x,xh,tag,z,az,xz⟩
  haveₛ⟨au,zu⟩ := rd_entry_transitive_l tu fu az
  exact ⟨(prod _).mpr ⟨a,au,x,xh,tag⟩,(sat _).mpr ⟨n,nw,a,au,inj,x,xh,tag,z,zu,az,xz⟩⟩

/-- 一条已出现的被动行对 H 的限制，在每个包含行号、长度界与 H 的较高层中存在。 -/
theoremₛ Eg_record_d.fragment_l (hw : M.IsOmega ω) (acc : Ra_acceptable_d k A L)
    (row : Eg_record_d k ω A L d F U) (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d A α X)
    (ll : M.mem L X) (wr : M.mem ω r) (rx : M.mem r X) (hx : M.mem H X) :
    ∃ T, M.mem T X ∧ Eg_piece_d ω r F H T :=
  eg_layer_piece_l Z oa lx (ja_value_trans_l K lx _ rx _ wr) rx
    (row.internal_l Z hw acc oa lx ll) hx

end YesMetaZFC.SetTheory.LargeCardinal
