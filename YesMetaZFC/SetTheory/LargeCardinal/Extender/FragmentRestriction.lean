import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedFragment
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalLayer

/-! # 较早片段的共同高度界

只检查有序对的第二坐标，就能由一份完整片段恢复全部较早片段。
含这份片段和测试池的任一旧层，都含有每份更早的片段。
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
variable {α β η χ μ l m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}

variable {U W : M.Domain}

set_predicate Eg_second_d / eg_second_m (T p) in M :=
  ⟪∃ z ∈ p, ∃ a ∈ z, ∃ x ∈ T, kpair0_sat_l(p,a,x)⟫

set_predicate Eg_clip_d / eg_clip_m (T B R) in M :=
  ⟪R ⊆ B ∧ ∀ p ∈ B, p ∈ R ↔ Eg_second_d(T,p)⟫

theoremₛ eg_second_delta_l {m} (T p : Term m) : (eg_second_m T p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))

theoremₛ eg_clip_delta_l {m} (T B R : Term m) : (eg_clip_m T B R).IsDelta0 :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (eg_second_delta_l ..)))

theoremₛ Eg_piece_d.unique_l (ext : Extensional M) (u : Eg_piece_d ω χ F W B)
    (v : Eg_piece_d ω χ F W R) : B = R :=
  ext.eq_of_same_members B R (fun p => (u p).trans (v p).symm)

theoremₛ Eg_piece_d.clip_l (piece : Eg_piece_d ω χ F W B) (sub : M.MemberSubset T W) :
    Eg_piece_d ω χ F T R ↔ Eg_clip_d T B R := by
  have read p :
      (∃ n, M.mem n ω ∧ ∃ a, Co_inj0_d n χ a ∧ ∃ x, M.mem x T ∧ KPair_d M p a x ∧ Eg_hit_d F a x) ↔
        M.mem p B ∧ Eg_second_d T p := by
    constructor
    · rintro ⟨n,nw,a,inj,x,xt,tag,hit⟩
      obtain_dep ⟨z,zp,az⟩ := (kpair_union_l M tag a).mpr (.inl rfl)
      exact ⟨(piece p).mpr ⟨n,nw,a,inj,x,sub x xt,tag,hit⟩,z,zp,a,az,x,xt,tag⟩
    · rintro ⟨pb,_,_,a,_,x,xt,tag⟩
      obtain_dep ⟨n,nw,c,inj,y,_,tag',hit⟩ := (piece p).mp pb
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
      exact ⟨n,nw,a,inj,x,xt,tag,hit⟩
  constructor
  · intro small
    have row p := (small p).trans (read p)
    exact ⟨fun p h => ((row p).mp h).1,fun p pb => (row p).trans (and_iff_right pb)⟩
  · intro cut p
    exact Iff.trans ⟨fun h => ⟨cut.1 p h,(cut.2 p (cut.1 p h)).mp h⟩,
      fun h => (cut.2 p h.1).mpr h.2⟩ (read p).symm

include Z in
theoremₛ Eg_piece_d.restrict_l (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d A α X)
    (tx : M.mem T X) (bx : M.mem B X) (piece : Eg_piece_d ω χ F W B) (sub : M.MemberSubset T W) :
    ∃ R, M.mem R X ∧ Eg_piece_d ω χ F T R := by
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ eg_second_m (.bound 1) .newest
    delta0 := deltaₛ eg_second_delta_l .. }
  let ρ : Env M 1 := ⟨fun _ => T,fun _ => X⟩
  have sat p : φ.toUnarySchema.denote ρ p ↔ Eg_second_d T p := readₛ eg_second_sat_l Z.1 ..
  obtain_dep ⟨R,rx,read⟩ := ja_separation_l Z oa lx bx φ ρ (fun _ => tx)
  exact ⟨R,rx,(piece.clip_l sub).mpr ⟨fun p h => ((read p).mp h).1,
    fun p pb => (read p).trans ((and_iff_right pb).trans (sat p))⟩⟩

include Z in
theoremₛ Eg_piece_d.bounded_l (lim : M.IsLimitOrdinal β) (lx : InnerModel.Ja_value_d A β X)
    (ht : Ra_height_d β X) (wi : M.mem W X) (bi : M.mem B X)
    (piece : Eg_piece_d ω χ F W B) :
    ∃ γ H, M.mem γ β ∧ Ra_layer_d A γ H ∧
      ∀ T, (M.mem T W ∨ T = W) → M.MemberSubset T W → ∃ R, M.mem R H ∧ Eg_piece_d ω χ F T R := by
  obtain_dep ⟨γ,H,gb,_,layer,wh,bh⟩ := ja_layer_pair_l Z lim lx ht wi bi
  refine ⟨γ,H,gb,layer,?_⟩
  obtain_dep ⟨a,oa,lh,_⟩ := layer
  intro T tw sub
  have th := tw.elim (ja_value_trans_l K lh W wh T) (fun eq => eq.symm ▸ wh)
  exact piece.restrict_l Z oa lh th bh sub

end YesMetaZFC.SetTheory.LargeCardinal
