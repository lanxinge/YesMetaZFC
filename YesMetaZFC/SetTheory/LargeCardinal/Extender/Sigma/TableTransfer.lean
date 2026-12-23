import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.LowerTables

/-! # 逐点理论表和商中条目
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d P i x y a b r A n z t h H D : M.Domain}
variable {F q p v w β m E B J L Q s T U W G ρ σ ν θ K : M.Domain}
variable {l : M.Domain}

/-- 三个名字逐点给出正确的低一级理论。写成内部公式，
以便在模型自己的自然数上对理论行号取最小反例。 -/
set_predicate Eu_hit_d / eu_hit_m (ω d L F A ρ p q r) in M using (Extensional M) :=
  ⟪∃ n a U P, n ∈ ω ∧ Co_inj0_d(n,L,a) ∧ rd_entry0_sat_l(a,U,F) ∧ P ∈ U ∧
    ∀ e, Fn0_d(L,d,e) → ∀ t, Cp0_d(n,L,d,a,e,t) → t ∈ P →
    ∀ i x T, Ew_value_d(d,L,p,e,i) → Ew_value_d(d,L,q,e,x) → Ew_value_d(d,L,r,e,T) →
      i ∈ ρ ∧ Rth_at_d(A,i,x,T)⟫

theoremₛ eu_hit_l : Eu_hit_d ω d L F A ρ p q r ↔
    Ew_big_d ω d L F (fun e => ∀ i x t, Ew_value_d d L p e i → Ew_value_d d L q e x →
      Ew_value_d d L r e t → M.mem i ρ ∧ Rth_at_d A i x t) := Iff.rfl

/-- 在给定界以下，逐点正确的表坍塌成一张正确的目标表。
取源高度时包括投射以上偶然存在的整表。 -/
set_predicate Eu_preserve_d / eu_preserve_m (ω d L F J A ρ E) in M using (Extensional M) :=
  ⟪∀ p q r a x T, rd_entry0_sat_l(p,a,J) → rd_entry0_sat_l(q,x,J) → rd_entry0_sat_l(r,T,J) →
    Eu_hit_d(ω,d,L,F,A,ρ,p,q,r) → Rth_at_d(E,a,x,T)⟫

theoremₛ Eu_preserve_d.restrict_l (sub : M.MemberSubset ρ θ)
    (keep : Eu_preserve_d ω d L F J A θ E) : Eu_preserve_d ω d L F J A ρ E := by
  intro p q r a x T pa qx rt hit
  refine keep _ _ _ _ _ _ pa qx rt (eu_hit_l.mpr ?_)
  refine (eu_hit_l.mp hit).mono_l fun e _ h i y t pi qy rt' => ?_
  haveₛ⟨ir,line⟩ := h i y t pi qy rt'
  exact ⟨sub _ ir,line⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
section

variable {kind : Ru_kind M}
variable (uq : Eu_quot_d k ω c X B R d H P L F G Q Y J b U S kind)
include Z uq

/-- 若逐点查询界落在源高度内，其商值是目标中的序数。 -/
theoremₛ Eu_quot_d.hit_bound_l (hx : Ra_height_d θ X) (ht : Ra_height_d β Y)
    (pa : Rd_entry_d p a J) (qx : Rd_entry_d q x J) (rt : Rd_entry_d r T J)
    (hit : Eu_hit_d ω d L F A θ p q r) : M.mem a β := by
  have node {v z} (vz : Rd_entry_d v z J) := (uq.raw.node _).mp (uq.collapse.function.bound_l vz).1
  have read := uq.read_l Z (l := 1) (ps := fun _ => p) (v := fun _ => a) (fun _ => pa)
    (KP.ord0_m .newest) (KP.ord0_delta_l _) (by closedₛ)
    (Φ := fun v => M.IsOrdinal (v 0)) (fun _ => KP.ord0_sat_l k ..)
  refine (ht a).mpr ⟨(uq.collapse.function.bound_l pa).2,read.mpr ?_⟩
  refine (eu_hit_l.mp hit).mono_l fun e fe h v eval => ?_
  haveₛ⟨y,_,qy,_⟩ := (node qx).value_l k fe
  haveₛ⟨t,_,rt',_⟩ := (node rt).value_l k fe
  exact ((hx _).mp (h _ _ _ (eval 0) qy rt').1).2

end

variable (uq : Eu_quot_d k ω c X B R d H P L F G Q Y J b U S (.step θ m D σ))
include Z uq

/-- 对目标中的任意查询，按给定两份实参名字选出表的名字。
不要求表的实参属于常值图。 -/
theoremₛ Eu_quot_d.query_l (lev : Rth_level_d k ω c X θ n A ρ) (nm : M.MemberSubset n m)
    (img : Eu_image_d ω X Y d L F J j ρ ν) (keep : Eu_preserve_d ω d L F J A ρ E)
    (av : M.mem a ν) (pa : Rd_entry_d p a J) (qx : Rd_entry_d q x J) :
    ∃ r T, Rd_entry_d r T J ∧ Rth_at_d E a x T ∧ Eu_hit_d ω d L F A ρ p q r := by
  have node {v z} (vz : Rd_entry_d v z J) := (uq.raw.node _).mp (uq.collapse.function.bound_l vz).1
  haveₛ⟨r,nr,read⟩ := uq.source.pointwise_l Z lev nm uq.measures (node pa) (node qx) ((img.read _ _ pa).mp av)
  haveₛ⟨T,_,rt⟩ := uq.collapse.function.2.1 _ ((uq.raw.node _).mpr nr)
  exact ⟨r,T,rt,keep _ _ _ _ _ _ pa qx rt read,read⟩

/-- 任意给定的第三个名字也可以双向判定。用目标表的唯一性识别
两个名字，再把它们在正条件上的等号带回逐点比较。 -/
theoremₛ Eu_quot_d.hit_iff_l (lev : Rth_level_d k ω c X θ n A ρ) (nm : M.MemberSubset n m)
    (dst : Rth_level_d k ω b Y β n E ν)
    (img : Eu_image_d ω X Y d L F J j ρ ν) (keep : Eu_preserve_d ω d L F J A ρ E)
    (pa : Rd_entry_d p a J) (qx : Rd_entry_d q x J) (rt : Rd_entry_d r T J) :
    M.mem a ν ∧ Rth_at_d E a x T ↔ Eu_hit_d ω d L F A ρ p q r := by
  have hw := uq.source.omega
  have node {v z} (vz : Rd_entry_d v z J) := (uq.raw.node _).mp (uq.collapse.function.bound_l vz).1
  constructor
  · rintro ⟨av,hit⟩
    haveₛ⟨s,W,sw,other,good⟩ := uq.query_l Z lev nm img keep av pa qx
    obtain rfl := dst.single_l hit other
    haveₛ⟨_,_,oa,lx,old⟩ := uq.order
    have sep := uq.source.separates_l Z uq.measures oa lx old
    have eq := (ew_cmp_iff_l true).mp ((uq.raw.equal_l Z hw uq.measures sep uq.collapse rt sw).mp rfl)
    refine eu_hit_l.mpr ((eq.and_l Z uq.measures hw (eu_hit_l.mp good)).mono_l fun e fe h i y t pi qy rt' => ?_)
    haveₛ⟨w,_,sw',_⟩ := (node sw).value_l k fe
    have same : t = w := h.1 _ _ rt' sw'
    exact same.symm ▸ h.2 _ _ _ pi qy sw'
  intro h
  refine ⟨(img.read _ _ pa).mpr ?_,keep _ _ _ _ _ _ pa qx rt h⟩
  refine (eu_hit_l.mp h).mono_l fun e fe yes i pi => ?_
  haveₛ⟨y,_,qy,_⟩ := (node qx).value_l k fe
  haveₛ⟨t,_,rt',_⟩ := (node rt).value_l k fe
  exact (yes _ _ _ pi qy rt').1

end YesMetaZFC.SetTheory.LargeCardinal
