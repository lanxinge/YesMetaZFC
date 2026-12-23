import YesMetaZFC.SetTheory.LargeCardinal.Extender.TableRelation
open scoped YesMetaZFC.Tactic.Slim

/-! # 截断表在混合元数下保持布尔运算
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y R j d d' P b A V n t h H D D' q p u μ E B : M.Domain}
variable {C Q s T W G K : M.Domain}

variable (k₀ : M.Models KP) in
/-- 在全部有限列上同时取交、相对补和全空间。 -/
set_predicate Ek_boolean_d / ek_boolean_m (ω d d' E) in M using k₀ :=
  ⟪(∀ A X, rd_entry0_sat_l(A,X,E) → (∀ t, Eg_tuple_d(ω,d,t) → t ∈ A) →
      ∀ t, Eg_tuple_d(ω,d',t) → t ∈ X) ∧
    ∀ A B C X Y T, rd_entry0_sat_l(A,X,E) → rd_entry0_sat_l(B,Y,E) → rd_entry0_sat_l(C,T,E) →
      (Ra_cut_d(B,A,C) → Ra_cut_d(Y,X,T)) ∧
      (rd_graph_sat_l[Rd_sym.diff] (A,B,A,C) → rd_graph_sat_l[Rd_sym.diff] (X,Y,X,T))⟫

theoremₛ Ek_boolean_d.comp_l (comp : Ek_comp_d E H G)
    (one : Ek_boolean_d ω d d' E) (two : Ek_boolean_d ω d' μ H) : Ek_boolean_d ω d μ G := by
  constructor
  · intro A X ax full
    haveₛ⟨P,ap,px⟩ := (comp _ _).mp ax
    exact two.1 _ _ px (one.1 _ _ ap full)
  intro A B C X Y T ax by' ct
  haveₛ⟨P,ap,px⟩ := (comp _ _).mp ax
  haveₛ⟨Q,bq,qy⟩ := (comp _ _).mp by'
  haveₛ⟨R,cr,rt⟩ := (comp _ _).mp ct
  obtain ⟨cut,diff⟩ := one.2 _ _ _ _ _ _ ap bq cr
  obtain ⟨cut',diff'⟩ := two.2 _ _ _ _ _ _ px qy rt
  exact ⟨fun h => cut' (cut h),fun h => diff' (diff h)⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (src : Eg_source_d ω d V)
    (map : Ra_delta_map_d k V W j) (db : Rd_entry_d d b j)
    (space : Fseq_space_d I ω d' K) (image : Ex_derived_d j K E)
include map db space image
include hw src

theoremₛ Ex_derived_d.boolean_l (low : M.MemberSubset d' b) : Ek_boolean_d ω d d' E := by
  constructor
  · intro A X ax full t tt
    haveₛ⟨n,nw,fn⟩ := tt
    haveₛ⟨D,D',_,sp,dd,sp'⟩ := src.spaces_l Z hw map db nw
    haveₛ⟨P,ap,sx⟩ := image _ _ ax
    have da : M.MemberSubset D A := fun s sd => full _ ⟨n,nw,(sp _).mp sd⟩
    have dp : M.MemberSubset D' P := by
      transferₛ from da via map.delta using [dd,ap] reading Formula.satisfies_subset_iff
    exact (sx _).mpr ⟨(space _).mpr ⟨n,nw,fn0_function_l k fn⟩,
      dp _ ((sp' _).mpr (fn.mono_target_l low))⟩
  intro A B C X Y T ax by' ct
  haveₛ⟨P,ap,sx⟩ := image _ _ ax
  haveₛ⟨Q,bq,sy⟩ := image _ _ by'
  haveₛ⟨R,cr,st⟩ := image _ _ ct
  constructor
  · intro cut
    have high : Ra_cut_d Q P R := by
      transferₛ from cut via map.delta using [bq,ap,cr,ra_cut_delta_l] reading ra_cut_sat_l
    apply ra_cut_iff_l.mpr
    intro t
    rw [st,sx,sy,ra_cut_iff_l.mp high]
    exact ⟨fun ⟨h,p,q⟩ => ⟨⟨h,p⟩,h,q⟩,fun ⟨⟨h,p⟩,_,q⟩ => ⟨h,p,q⟩⟩
  intro diff
  have high : Rd_fun_d .diff P Q P R := by
    transferₛ from diff via map.delta using [ap,bq,ap,cr,k,rd_graph_delta_l,rd_graph_closed_l] reading rd_graph_sat_l
  intro t
  change M.mem t T ↔ M.mem t X ∧ ¬ M.mem t Y
  rw [st,sx,sy,high]
  exact ⟨fun ⟨h,p,q⟩ => ⟨⟨h,p⟩,fun u => q u.2⟩,fun ⟨⟨h,p⟩,q⟩ => ⟨h,p,fun u => q ⟨h,u⟩⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
