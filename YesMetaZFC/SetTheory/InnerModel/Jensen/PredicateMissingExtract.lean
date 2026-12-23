import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMissingReadback
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMissingTrace

/-! # 源内同时读回每个截面并取并集
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y e S j P P' x y a A V n α η Q T U W G ζ a' : M.Domain}
variable {G' K : M.Domain}

variable (e : Extensional M) in
/-- 选择含 x 的一行 P，并用截面码 U,V 检验它的像是否落在目标真表内。 -/
set_predicate Rmf_pick_d / rmf_pick_m (ω ζ G S a x) in M using e :=
  ⟪Rth_scope_d(ω,a,x) ∧ ∃ P ∈ G, x ∈ P ∧ ∃ U ∈ G, ∃ V ∈ G,
    Rmf_code_d(ω,ζ,G,a,U,V) ∧ Rmf_mark_d(S,U,V,P)⟫

theoremₛ rmf_pick_delta_l {n} (ω ζ G S a x : Term n) :
    (rmf_pick_m ω ζ G S a x).IsDelta0 :=
  .conj (rth_scope_delta_l ..) (.existsMem _ (.conj (.mem ..)
    (.existsMem _ (.existsMem _ (.conj (rmf_code_delta_l ..) (rmf_mark_delta_l ..))))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

theoremₛ Rmf_trace_d.pick_l (tr : M.TransitiveSet X) (map : Ra_delta_map_d k X Y j)
    (num : Rd_entry_d ω ω j) (aa : Rd_entry_d a a' j) (gg : Rd_entry_d G G' j)
    (tg : M.mem T G') (slice : ∀ y, M.mem y V ↔ M.mem y T ∧ Rth_scope_d ω a' y)
    (image : Rst_image_d j W V) (ord : M.IsOrdinal ζ) (az : M.mem a ζ)
    (trace : Rmf_trace_d ω ζ G j S T) (x : M.Domain) :
    M.mem x W ↔ Rmf_pick_d ω ζ G S a x := by
  refine (image.read_l Z tr map num aa gg tg slice x).trans (and_congr Iff.rfl
    (exists_congr fun P => and_congr_right fun pg => and_congr Iff.rfl ?_))
  constructor
  · rintro ⟨P',pp,ok⟩
    haveₛ⟨U,ug,V,vg,code⟩ := rmf_code_l Z ord az ⟨P,pg⟩ ω
    exact ⟨U,ug,V,vg,code,(trace aa ug vg pg pp code).mpr ok⟩
  rintro ⟨U,ug,V,vg,code,hit⟩
  haveₛ⟨P',_,pp⟩ := map.inject.1.2.2 _ (tr _ (map.inject.1.input_mem_of_pairMember gg) _ pg)
  exact ⟨P',pp,(trace aa ug vg pg pp code).mp hit⟩

/-- 所有截面只使用一张三元表 S，合并时仅在 ⋃G 上作一次有界分离。 -/
theoremₛ rmf_union_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (wx : M.mem ω X) (zx : M.mem ζ X) (gx : M.mem G X) (sx : M.mem S X) :
    ∃ W, M.mem W X ∧ ∀ x, M.mem x W ↔
      ∃ a, M.mem a ζ ∧ M.MemberSubset ω a ∧ Rmf_pick_d ω ζ G S a x := by
  haveₛ⟨Q,qx,un⟩ := (ja_value_closed_l K oa lx).1.exists_l k .union gx gx gx
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ set! (x ω ζ G S) ⟪∃ a ∈ ζ, ω ⊆ a ∧ ⌜rmf_pick_m⌝ₚ(ω,ζ,G,S,a,x)⟫
    delta0 := deltaₛ .existsMem _ (.conj (.atom ..) (rmf_pick_delta_l ..)) }
  let η := envₛ[ω,ζ,G,S]
  have sat x : φ.toUnarySchema.denote η x ↔
      ∃ a, M.mem a ζ ∧ M.MemberSubset ω a ∧ Rmf_pick_d ω ζ G S a x := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_subset_iff,rmf_pick_sat_l Z.1]
    rfl
  haveₛ⟨W,wX,cut⟩ := ja_separation_l Z oa lx qx φ η (by rowₛ)
  refine ⟨W,wX,fun x => (cut _).trans ((and_congr Iff.rfl (sat _)).trans (and_iff_right_of_imp ?_))⟩
  rintro ⟨_,_,_,_,P,pg,xp,_⟩
  exact (un x).mpr ⟨P,pg,xp⟩

end YesMetaZFC.SetTheory.InnerModel
