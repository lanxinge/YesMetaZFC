import YesMetaZFC.SetTheory.InnerModel.Jensen.RelationMicro

/-! # 活动谓词的名字消去

若 d 只是前驱的序数高度，可用序数性认出低标签。名字的每个成员都要有
一个低标签。满足此条件后，对其成员关系的一行施行测度量词即可。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {κ W d U D ω Y G R x : M.Domain}
local_alias "Good" => Rj_rel_d W (fun r => M.mem r G)

variable (e : Extensional M) in
set_predicate Rj_measure_d / rj_measure_m (d U R x) in M using e :=
  ⟪∃ A ∈ U, ∀ i, i ∈ A ↔ i ∈ d ∧ rd_entry0_sat_l(x,i,R)⟫

def Rj_quantified_d (W d U G : M.Domain) : Prop :=
  ∀ R, M.mem R G → Rj_rel_d W (fun r => M.mem r G) (fun x _ => Rj_measure_d d U R x)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
variable (alg : Rj_algebra_d κ W (fun r => M.mem r G))
  (od : M.IsOrdinal d) (dw : M.MemberSubset d W) (bd : ∀ x, M.mem x U → M.MemberSubset x d)
  (q : Rj_quantified_d W d U G)
include alg

theoremₛ Rj_chart_m.read_old_l (h : Rj_chart_m W (fun r => M.mem r G) D) :
    Good (fun a i => M.mem i (h.π a)) := by
  refine ((h.member.flip_l alg).comp_l alg h.old).congr_l ?_
  intro a _ i iw
  constructor
  · rintro ⟨_,_,hit,eq⟩
    exact eq ▸ hit
  · intro hit
    obtain_dep ⟨b,bw,bi⟩ := h.onto i (h.sub i iw)
    exact ⟨b,bw,bi.symm ▸ hit,bi⟩

include Z od in
theoremₛ Rj_algebra_d.low_l : Good (fun i _ => M.mem i d) := by
  by_cases inside : M.mem d W
  · exact alg.membership_l.post_l alg (alg.const_l Z inside)
  have ord := alg.bounded alg.index (φ := KP.ord0_m (.bound 1)) (KP.ord0_delta_l ..)
    (by simp -implicitDefEqProofs) (fun _ i _ => M.IsOrdinal i) (fun _ => KP.ord0_sat_l k ..)
  refine ord.congr_l fun i iw _ _ => ⟨fun oi => ?_,od.mem⟩
  rcases KP.ordinal_trichotomy_l k oi od with rfl | lt | gt
  · exact (inside iw).elim
  · exact lt
  · exact (inside (alg.trans _ iw d gt)).elim

include Z od dw bd q

/-- 对新名字也成立的测度判定，不要求其值已经是原层的元素。 -/
theoremₛ Rj_chart_m.measure_l (h : Rj_chart_m W (fun r => M.mem r G) D) :
    Good (fun a _ => M.mem (h.π a) U) := by
  have low := h.old.comp_l alg (alg.low_l Z od)
  have sub : Good (fun a _ => M.MemberSubset (h.π a) d) := by
    refine (((h.member.flip_l alg).imp_l alg (low.flip_l alg)).all_l alg).congr_l ?_
    intro a aw _ _
    constructor
    · intro all i ia
      obtain_dep ⟨b,bw,rfl⟩ := h.onto i (h.tr _ (h.into_l aw) i ia)
      obtain_dep ⟨_,_,eq,small⟩ := all b bw ia
      exact eq.symm ▸ small
    · intro small b _ ba
      exact ⟨_,dw _ (small _ ba),rfl,small _ ba⟩
  obtain_dep ⟨R,rg,read⟩ := h.read_old_l alg
  refine (sub.and_l alg (q R rg)).congr_l ?_
  intro a aw _ _
  have row (s : M.MemberSubset (h.π a) d) i :
      M.mem i (h.π a) ↔ M.mem i d ∧ Rd_entry_d a i R :=
    ⟨fun m => ⟨s i m,(read a aw i (dw i (s i m))).mpr m⟩,
     fun ⟨id,hit⟩ => (read a aw i (dw i id)).mp hit⟩
  constructor
  · rintro ⟨s,A,au,cut⟩
    exact Z.1.eq_of_same_members A (h.π a) (fun i => (cut i).trans (row s i).symm) ▸ au
  · exact fun m => ⟨bd _ m,_,m,row (bd _ m)⟩

/-- 宏后继中的集合在原层上的迹是一张可用的关系表。
量化层内的自然数，故也覆盖模型内部的非标准有限构造。 -/
theoremₛ Rj_algebra_d.measured_step_l (hw : M.IsOmega ω) (step : Ja_step_d U W Y)
    (xy : M.mem x Y) : Good (fun i _ => M.mem i x) := by
  obtain_dep ⟨D,cd,xd⟩ := alg.successor_l Z hw (fun h => h.measure_l Z alg od dw bd q) (by
    intro F
    obtainₛ B,sep := ⟪i ∈ ω | ∀ S, rd_entry0_sat_l(i,S,F) → ∃ D,
      (Formula.satisfies_isTransitive_iff(D) ∧ W ⊆ D ∧ ∃ R T, R ∈ G ∧ T ∈ G ∧ Rj_table_d(W,D,R,T)) ∧ S ∈ D⟫
    exact ⟨B,sep⟩) step xy
  obtain ⟨h⟩ := cd.chart_l
  obtain_dep ⟨a,aw,rfl⟩ := h.onto x xd
  exact Rj_rel_d.post_l alg (P := fun i b => M.mem i (h.π b)) ((h.read_old_l alg).flip_l alg) (alg.const_l Z aw)

end YesMetaZFC.SetTheory.InnerModel
