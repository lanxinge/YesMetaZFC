import YesMetaZFC.SetTheory.LargeCardinal.Extender.Seed.Separation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteSections

/-! # 用临界点消去有限关系的末坐标
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X Y e R S d P y b r A n t h p u v β χ B Q s T : M.Domain}
variable {ρ K : M.Domain}

variable (e : Extensional M) in
private set_predicate Eo_last_d / eo_last_m (S T Q n d R p) in M using e :=
  ⟪∃ s ∈ S, ∃ y ∈ Q, kpair0_sat_l(p,s,y) ∧
    ∃ t ∈ T, Ra_fs_append_d(n,s,t,d) ∧ rd_entry0_sat_l(t,y,R)⟫

private theoremₛ eo_last_delta_l {b} (S T Q n d R p : Term b) :
    (eo_last_m S T Q n d R p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.existsMem _ (.conj (ra_fs_append_delta_l ..) (rd_entry0_delta_l ..)))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z in
/-- 在目标中对 R 的末坐标代入 d。截面只是旧乘积 S × Q 的子集，
故可以在 X 内继续消去坐标。对整个颜色集 Q 同时取截面。 -/
theoremₛ Ra_agree_d.last_l (cx : Rd_closed_d X) (oy : M.IsOrdinal β)
    (ly : InnerModel.Ja_value_d A β Y) (agree : Ra_agree_d χ X Y)
    (sx : M.mem S X) (qx : M.mem Q X) (ty : M.mem T Y)
    (ny : M.mem n Y) (dy : M.mem d Y) (ry : M.mem R Y) :
    ∃ B, M.mem B X ∧ ∀ s, M.mem s S → ∀ y, M.mem y Q → ∀ t,
      M.mem t T → Ra_fs_append_d n s t d → (Rd_entry_d s y B ↔ Rd_entry_d t y R) := by
  haveₛ⟨P,px,prod⟩ := ja_prod_l k cx sx qx
  let φ : Delta0UnarySchema 6 := {
    code := closedₛ set! (p S T Q n d R) ⟪⌜eo_last_m⌝ₚ(S,T,Q,n,d,R,p)⟫
    delta0 := deltaₛ eo_last_delta_l .. }
  let ρ := envₛ[S,T,Q,n,d,R]
  have read p : φ.toUnarySchema.denote ρ p ↔ Eo_last_d S T Q n d R p := readₛ eo_last_sat_l Z.1 ..
  have sy := agree.sub _ sx
  have qy := agree.sub _ qx
  haveₛ⟨B,by',cut⟩ := ja_separation_l Z oy ly (agree.sub _ px) φ ρ (by rowₛ)
  have bx := agree.subset_l k cx (ja_value_closed_l K oy ly).1 px by' (fun _ h => ((cut _).mp h).1)
  refine ⟨B,bx,fun s ss y yq t tt st => ?_⟩
  constructor
  · rintro ⟨p,tag,pb⟩
    haveₛ⟨u,_,v,_,pair,r,_,sr,rv⟩ := (read p).mp ((cut _).mp pb).2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag pair
    exact sr.unique_l Z.1 st ▸ rv
  intro ty'
  haveₛ⟨p,tag⟩ := I.total s y
  exact ⟨p,tag,(cut _).mpr ⟨(prod p).mpr ⟨s,ss,y,yq,tag⟩,
    (read _).mpr ⟨s,ss,y,yq,tag,t,tt,st,ty'⟩⟩⟩

end YesMetaZFC.SetTheory.InnerModel
