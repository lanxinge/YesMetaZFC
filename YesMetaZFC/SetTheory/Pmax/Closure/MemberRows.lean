import YesMetaZFC.SetTheory.Pmax.Closure.BoundedRepresentatives
import YesMetaZFC.SetTheory.Pmax.Closure.InitialGlue

/-! # 共同原始商中的整行成员截面 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 共同商中常值行的成员恰由整个跨行函数池表示。传递原行给出成员向下封闭的截面。 -/
theorem cl_member_row_l {X κ U R G c P C T A : M.Domain}
    (cover : Cl_kp_cover_d Z X) (base : Base_d κ U) (Rmem : Rd_fun_d .mem X X X R)
    (pool : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d κ X f)
    (model : Rp_model_d I κ X U R c G P C T) (kX : M.mem κ X)
    (aX : M.mem A X) (tr : M.TransitiveSet A) (ne : ∃ z, M.mem z A) :
    ∃ g b D, Rd_entry_d g b P ∧ (∀ i y, Rd_entry_d i y g ↔ M.mem i κ ∧ y = A) ∧
      (∀ x, M.mem x D ↔ M.mem x C ∧ Rd_entry_d x b T) ∧ Cl_initial_d D C T ∧
      ∀ x, M.mem x D ↔ ∃ f, M.mem f G ∧ Fn0_d κ A f ∧ Rd_entry_d f x P := by
  obtain_dep ⟨z,zA⟩ := ne
  obtain_dep ⟨g,gX,gf,constant⟩ := cl_constant_cover_l Z cover kX aX
  obtain_dep ⟨b,_,gb⟩ := model.map.projection.2.2 g ((pool g).mpr ⟨gX,gf⟩)
  let ψ : UnarySchema 2 := {code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)}
  let ρ : Env M 2 := ⟨Fin.cases b (fun _ => T),fun _ => T⟩
  obtain_dep ⟨D,cut⟩ := ZF.separation_exists_d Z ψ ρ C
  have below x : M.mem x D ↔ M.mem x C ∧ Rd_entry_d x b T :=
    (cut x).trans (and_congr_right fun _ => readₛ rd_entry0_sat_l Z.1 ..)
  have sub : M.MemberSubset A X := by
    obtain_dep ⟨D,_,_,ss,own,tr,_,_,_⟩ := cover [A] (by simpa using aX)
    exact fun t ht => ss t (tr A (own A (by simp)) t ht)
  have read x : M.mem x D ↔ ∃ f, M.mem f G ∧ Fn0_d κ A f ∧ Rd_entry_d f x P := by
    constructor
    · intro xD
      obtain_dep ⟨xC,xb⟩ := (below x).mp xD
      exact cl_member_representative_l Z cover base Rmem pool model kX aX zA constant gb xC xb
    · rintro ⟨f,fG,ff,fx⟩
      have rel : Rp_rel_d I X U R f g := by
        refine ⟨κ,base.top,fun i ik => ?_⟩
        obtain_dep ⟨v,vA,iv⟩ := ff.2.1 i ik
        have vX := sub v vA
        exact_pack ⟨v,vX,A,aX,iv,(constant i A).mpr ⟨ik,rfl⟩,(cl_mem_graph_l K Rmem).mpr ⟨vX,aX,vA⟩⟩
      exact (below x).mpr ⟨model.map.projection.output_mem_of_pairMember fx,(model.relation f g x b fx gb).mpr rel⟩
  refine_pack ⟨g,b,D,gb,constant,below,⟨fun x xD => ((below x).mp xD).1,?_⟩,read⟩
  intro x xD y yC yx
  obtain_dep ⟨f,fG,ff,fx⟩ := (read x).mp xD
  obtain_dep ⟨h,hy⟩ := (model.map.range y).mp yC
  obtain_dep ⟨B,bU,on⟩ := (model.relation h f y x hy fx).mp yx
  have rel : Rp_rel_d I X U R h g := by
    refine ⟨B,bU,fun i ib => ?_⟩
    obtain_dep ⟨u,uX,v,_,iu,iv,uv⟩ := on i ib
    have vA := (ff.bound_l iv).2
    have uA := tr v vA u ((cl_mem_graph_l K Rmem).mp uv).2.2
    exact_pack ⟨u,uX,A,aX,iu,(constant i A).mpr ⟨base.bounds B bU i ib,rfl⟩,(cl_mem_graph_l K Rmem).mpr ⟨uX,aX,uA⟩⟩
  exact (below y).mpr ⟨yC,(model.relation h g y b hy gb).mpr rel⟩

end YesMetaZFC.SetTheory.Pmax
