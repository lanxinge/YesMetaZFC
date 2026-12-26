import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParallelQuery

/-! # 共用理论列的逐项读法
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j i x y a b A t h D F q p v w : M.Domain}
variable {β E B T G θ K l : M.Domain}

/-- 低于投射的任一真表都给出 Φ 在该界内精确的截面。 -/
def Rj_col_d (X D p t : M.Domain) (Φ : M.Domain → Prop) : Prop :=
  ∀ a T, M.IsOrdinal a → M.MemberSubset a X → Rth_at_d D a p T →
    ∀ x, Rd_entry_d x t T ↔ M.mem x a ∧ Φ x

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

theoremₛ Rj_val_d.col_l {g : Ru_kind M} (cx : Rd_closed_d X) (low : g.low X)
    (row : Ru_row_d k ω c X θ D g) (px : M.mem p X)
    (mem : ∀ w, Rj_arg_d X g w → M.mem w X)
    {Φ : M.Domain → Prop} {F : (Fin 2 → M.Domain) → Prop} {G : (Fin 3 → M.Domain) → Prop}
    (val : Rj_val_d X g (l := 1) (fun v => Φ (v 0)) F)
    (read : ∀ v, (∀ i, M.mem (v i) X) → (F v ↔ G (Fin.cases p v)))
    (query : Rth_query_d k ω c X t (Rj_lookup_d X g.uses_table G)) :
    Rj_col_d X D p t Φ := by
  intro a T oa sub tab x
  refine (query.lookup_l Z cx low row px oa sub tab).trans (and_congr_right fun xa => ?_)
  have xx := sub x xa
  refine Iff.trans ?_ (val (fun _ => x) (fun _ => xx)).symm
  exact exists_congr fun w => and_congr_right fun iw => (read _ (Fin.cases (mem w iw) (fun _ => xx))).symm

/-- 固定列号在两边同时读对整列。这里只需要参数能取像，不需要理论本身已取像。 -/
theoremₛ Rj_def_d.column_l (hw : M.IsOmega ω) {sx : Spred_d I c X A R} {sy : Spred_d I e Y B S}
    {g h : Ru_kind M} (lang : Rj_lang_d k X Y j g h) (cy : Rd_closed_d Y)
    (low : g.low X) (sub : h.low Y) (src : Ru_row_d k ω c X θ D g) (dst : Ru_row_d k ω e Y β E h)
    {Φ Ψ : M.Domain → Prop}
    (test : Rj_def_d sx sy j g h (l := 1) (fun v => Φ (v 0)) (fun v => Ψ (v 0))) :
    ∃ p q t, Rd_entry_d p q j ∧ Rd_entry_d t t j ∧ Rj_col_d X D p t Φ ∧ Rj_col_d Y E q t Ψ := by
  haveₛ⟨_,_,⟨p,q,pq,F,G,form,a,b⟩,left,right⟩ := test
  haveₛ⟨φ,pr,hc,first,second⟩ := form.lookup_l Z lang.tx lang.ty g.uses_table
  haveₛ⟨t,tt,x,y⟩ := lang.map.column_l Z hw sx sy lang.tx lang.ty lang.cx cy pr hc
    (Φ := Rj_lookup_d X g.uses_table F) (Ψ := Rj_lookup_d Y g.uses_table G) first second
  have fn := lang.map.inject.1
  rw [lang.same] at y
  exact ⟨p,q,t,pq,tt,left.col_l Z lang.cx low src (fn.input_mem_of_pairMember pq) lang.mx a x,
    right.col_l Z cy sub dst (fn.output_mem_of_pairMember pq) lang.my b y⟩

end YesMetaZFC.SetTheory.InnerModel
