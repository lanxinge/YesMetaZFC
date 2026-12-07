import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateJoin
import YesMetaZFC.SetTheory.LargeCardinal.Demand.PrefixPullbackImage
import YesMetaZFC.Model.SetTheory.Images.OrdinalSequenceImage

/-! # 同一算术表和前缀核验在外部模型中的精确识别 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal LargeCardinal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (Z : M.Models ZF) (ZE : E.Models ZF)
variable (e : M.Domain → E.Domain) (ei : Function.Injective e)
variable (ef : ∀ a y, E.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
local_alias "K" => ZF.modelsKP Z
local_alias "H" => ZF.modelsKP ZE
local_alias "I" => kp_pair_l K
local_alias "I'" => kp_pair_l H

include Z ZE ei ef in
/-- 原自然数配对双射的实际像仍是全双射。 -/
theorem kq_digits_image_l {ω N : M.Domain} (digits : Npair_d I ω N) :
    Npair_d I' (e ω) (e N) := by
  obtain_dep ⟨L,prod,bij⟩ := digits
  refine ⟨e L,image_product_l (hEN := ZE.1) (hPN := KP.exists_pair H) e ei ef prod,
    image_injection_l (hEN := ZE.1) (hPN := KP.exists_pair H) e ei ef bij.1,fun b bw => ?_⟩
  obtain ⟨a,aw,rfl⟩ := (ef ω b).mp bw
  obtain_dep ⟨p,pL,pa⟩ := bij.2 a aw
  exact ⟨e p,(image_member_l e ei ef).mpr pL,(image_entry_iff_l e ei ef (KP.exists_pair K) ZE.1 p a N).mp pa⟩

include Z ZE ei ef in
/-- 算术表在新背景上逐项计算规范配对，读取的仍是原表的成员。 -/
theorem kq_pair_table_image_l {ω L J : M.Domain} (hw : M.IsOmega ω)
    (prod : M.IsCartesianProduct I L ω ω) (fn : M.IsSetFunctionFromTo I J L ω)
    (tab : ∀ a b k, Kq_pair_d L J a b k ↔ M.mem a ω ∧ M.mem b ω ∧ Oc_pair_d I a b k) :
    ∀ a b k, Kq_pair_d (e L) (e J) a b k ↔ E.mem a (e ω) ∧ E.mem b (e ω) ∧ Oc_pair_d I' a b k := by
  have em {a b} := image_member_l e ei ef (a := a) (b := b)
  have entry := image_entry_iff_l e ei ef (KP.exists_pair K) ZE.1
  have funE := image_function_l (hEN := ZE.1) (hPN := KP.exists_pair H) e ei ef fn
  intro a b k
  constructor
  · rintro ⟨p,pL,ab,pk⟩
    obtain ⟨p₀,pL₀,rfl⟩ := (ef L p).mp pL
    obtain_dep ⟨a₀,aw,b₀,bw,pab⟩ := (prod p₀).mp pL₀
    obtain ⟨k₀,_,rfl⟩ := (ef ω k).mp (funE.output_mem_of_pairMember pk)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l E ab (image_kpair_l e ef pab)
    exact ⟨em.mpr aw,em.mpr bw,oc_pair_image_l Z ZE e ei ef
      ((tab a₀ b₀ k₀).mp ⟨p₀,pL₀,pab,(entry p₀ k₀ J).mpr pk⟩).2.2⟩
  · rintro ⟨aw,bw,ab⟩
    obtain ⟨a₀,aw₀,rfl⟩ := (ef ω a).mp aw
    obtain ⟨b₀,bw₀,rfl⟩ := (ef ω b).mp bw
    have ow := hw.isOrdinal K
    obtain ⟨k₀,hk⟩ := oc_pair_exists_l I Z (ow.mem aw₀) (ow.mem bw₀)
    obtain rfl := oc_pair_unique_l I' ZE ab (oc_pair_image_l Z ZE e ei ef hk)
    obtain_dep ⟨p,pL,pab,pk⟩ := (tab a₀ b₀ k₀).mpr ⟨aw₀,bw₀,hk⟩
    exact ⟨e p,em.mpr pL,image_kpair_l e ef pab,(entry p k₀ J).mp pk⟩

include Z ZE ei ef in
/-- 真实有限图的字面像继续检查每个输出位，包括新实数的实际有限初段。 -/
theorem kq_join_graph_image_l {ω L J N o F g : M.Domain} (map : Pf_map_d I ω F g)
    (read : ∀ u v n, Rd_entry_d u v g → M.mem n ω → Fn0_d n ω u → Kq_join_prefix_d ω L J N o n u v) :
    Pf_map_d I' (e ω) (e F) (e g) ∧ ∀ u v n, Rd_entry_d u v (e g) → E.mem n (e ω) → Fn0_d n (e ω) u →
      Kq_join_prefix_d (e ω) (e L) (e J) (e N) (e o) n u v := by
  refine ⟨pf_map_image_l Z ZE e ei ef map,fun u v n uv nw fu => ?_⟩
  obtain_dep ⟨u₀,v₀,uv₀,rfl,rfl⟩ := (image_entries_l e ef map.function.1.1 u v).mp uv
  obtain ⟨n₀,nw₀,rfl⟩ := (ef ω n).mp nw
  have h := read u₀ v₀ n₀ uv₀ nw₀ ((rq_fn_image_l Z ZE e ei ef n₀ ω u₀).mpr fu)
  let ρ : Env M 8 := ⟨fun i => [ω,L,J,N,o,n₀,u₀,v₀].get i,fun _ => o⟩
  let t : Fin 8 → Term 8 := .bound
  exact (kq_join_prefix_sat_l ZE.1 (image_env_l e ρ) ..).mp
    ((delta0_image_l e ei ef (kq_join_prefix_delta_l ..) ρ).mp
      ((kq_join_prefix_sat_l Z.1 ρ (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6) (t 7)).mpr h))

end YesMetaZFC.SetTheory.Pmax
