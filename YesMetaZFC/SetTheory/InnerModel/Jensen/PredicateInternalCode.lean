import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInternalOrderType
import YesMetaZFC.SetTheory.InnerModel.Order.LocalSuccessor

/-! # 层内隶属关系码与传递模型中的相对层级
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Model.Forcing.Internal
universe u
variable {M : Structure.{u}}
variable {X Y R j f P i x y a b r A V h p β T U W N ρ θ : M.Domain}
variable {K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

/-- 层内的双射给出同一层中的隶属关系码，全部量词以取值界 X 为界。 -/
theoremₛ ja_membership_code_l (ob : M.IsOrdinal β) (ly : Ja_value_d P β Y)
    (xy : M.mem X Y) (tx : M.TransitiveSet X) (ay : M.mem a Y) (fy : M.mem f Y)
    (bij : M.IsSetBijectionFromTo I f a X) :
    ∃ R, M.mem R Y ∧ M.IsSetRelationOn I R a ∧ Wc_map_d a R X f := by
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ set! (j i X f) ⟪∃ x ∈ X, ∃ y ∈ X,
      ⌜rd_entry0_m⌝ₚ(i,x,f) ∧ ⌜rd_entry0_m⌝ₚ(j,y,f) ∧ x ∈ y⟫
    delta0 := deltaₛ .existsMem _ (.existsMem _
      (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem ..)))) }
  let ρ := envₛ[X,f]
  have sat i j : φ.denote ρ i j ↔ ∃ x, M.mem x X ∧ ∃ y, M.mem y X ∧
      Rd_entry_d i x f ∧ Rd_entry_d j y f ∧ M.mem x y := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1,Formula.satisfies_mem_iff]
    rfl
  haveₛ⟨R,read⟩ := rw_rel_exists_l k φ ρ a
  have tr := ja_value_trans_l K ly
  have pars : ∀ i, M.mem (ρ.bound i) Y := by rowₛ
  haveₛ⟨T,ty,_,rt⟩ := rw_rel_enclosed_l k (ja_value_closed_l K ob ly).1 tr φ ρ
    (fun i => ja_transitive_enclosure_l Z ly (pars i)) (ja_transitive_enclosure_l Z ly ay) read
  have rel : M.IsSetRelationOn I R a := by
    refine ⟨?_,fun _ _ h => read.bounded_l.entry_l h⟩
    intro p pr
    haveₛ⟨i,_,j,_,tag⟩ := read.bounded_l _ pr
    exact ⟨i,j,tag⟩
  refine ⟨R,tr _ ty _ rt,rel,tx,fn0_of_function_l k bij.1.1,bij.2,?_⟩
  intro i ia x xx ix y yx
  constructor
  · intro h
    haveₛ⟨j,ja,jy⟩ := bij.2 _ yx
    exact ⟨j,ja,(read.entry_l k).mpr ⟨ja,ia,(sat j i).mpr ⟨y,yx,x,xx,jy,ix,h⟩⟩,jy⟩
  rintro ⟨j,_,ji,jy⟩
  haveₛ⟨_,_,_,_,jh,ih,lt⟩ := (sat _ _).mp ((read.entry_l k).mp ji).2.2
  obtain rfl := bij.1.1.1.2 _ _ _ jy jh
  obtain rfl := bij.1.1.1.2 _ _ _ ix ih
  exact lt

include Z in
/-- 传递 KP 载体含有谓词和层号时，亦含有该谓词在这个层号上的整个层。 -/
theoremₛ rt_ja_value_mem_l (tr : M.TransitiveSet Y) (ne : Nonempty {x // M.mem x Y})
    (l : (rt_model_l Y ne).Models KP) (ry : M.mem R Y)
    (by' : M.mem b Y) (lv : Ja_value_d R b V) : M.mem V Y := by
  let N := rt_model_l Y ne
  let r : N.Domain := ⟨R,ry⟩
  let i : N.Domain := ⟨b,by'⟩
  haveₛ⟨W,lw⟩ := ja_value_exists_l (rt_model_kpi_l Z tr ne l) r i
  have out : Ja_value_d R b W.val := Ja_value_d.image_l (M := N) (N := M)
    Subtype.val (fun _ _ h => Subtype.ext h) (rt_model_full_l tr ne) (A := r) (a := i) (Y := W) lw
  exact (ja_value_unique_l K lv out).symm ▸ W.property

end YesMetaZFC.SetTheory.InnerModel
