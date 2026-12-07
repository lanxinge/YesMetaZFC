import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredActivity

/-! # 已选吸收枝的规范低层返回列 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 先沿指定坍塌反向读取原节点，再沿原枝腿和原极限返回图取值。 -/
set_predicate Nm_branch_leg_d / nm_branch_leg_m (C P η i f) in M :=
  ⟪(∀ p ∈ f, ∃ x y, eb_pair(p,x,y)) ∧
    (∃ s l, esp_entry(i,s,C) ∧ esp_entry(i,l,P) ∧
      ∀ x y, esp_entry(x,y,f) ↔
        (∃ a b, esp_entry(a,x,s) ∧ esp_entry(a,b,l) ∧ esp_entry(b,y,η)))⟫

/-- 把原吸收枝的全部返回腿同时改写到指定坍塌表，结果是内部集合函数。
原枝极限和返回图仍直接参与每一行的复合式。 -/
theorem It_cone_d.collapse_returns_l
    {ω α T Q G B d U S P C v V η : M.Domain} (hw : M.IsOmega ω)
    (tree : It_diagram_d I ω α T Q G) (inside : M.MemberSubset B α)
    (cone : It_cone_d I ω B Q G d U S P) (ret : Smap_d I ω d v U V η)
    (cfn : M.IsSetFunction I C) (cdom : M.IsDomainOf I α C)
    (table : ∀ i f c X R, Rd_entry_d i f C → Rd_entry_d i c Q → Smdl_d I c X R →
      ∃ Y a T, Wc_iso_d X R Y f ∧ Smem_d I a Y T ∧ Smap_d I ω c a X Y f) :
    ∃ F, M.IsSetFunction I F ∧ M.IsDomainOf I B F ∧
      (∀ i f, Rd_entry_d i f F ↔ M.mem i B ∧ Nm_branch_leg_d C P η i f) ∧
      ∀ i f s l c X R, Rd_entry_d i f F → Rd_entry_d i s C → Rd_entry_d i l P →
        Rd_entry_d i c Q → Smdl_d I c X R →
        ∃ Y a T, Wc_iso_d X R Y s ∧ Smem_d I a Y T ∧
          Smap_d I ω c a X Y s ∧ Smap_d I ω a v Y V f ∧
          ∃ g, Smap_d I ω c v X V g ∧ It_comp_d l η g ∧ It_comp_d s f g := by
  have row i s l c X R (is : Rd_entry_d i s C) (il : Rd_entry_d i l P)
      (ic : Rd_entry_d i c Q) (mx : Smdl_d I c X R) :
      ∃ Y a T f, Wc_iso_d X R Y s ∧ Smem_d I a Y T ∧ Smap_d I ω c a X Y s ∧
        Smap_d I ω a v Y V f ∧ Nm_branch_leg_d C P η i f ∧
        ∃ g, Smap_d I ω c v X V g ∧ It_comp_d l η g ∧ It_comp_d s f g := by
    obtain_dep ⟨Y,a,T,iso,my,es⟩ := table i s c X R is ic mx
    obtain_dep ⟨u,bu,inv⟩ := ZF.exists_inverseBijectionWithPairs Z I (iso.bijection_l (ZF.modelsKP Z))
    have eu := smap_of_iso_l I Z hw my.1 mx bu (fun x y z w xz yw =>
      (es.relation_l I Z hw mx my.1 ((inv x z).mp xz) ((inv y w).mp yw)).symm)
    obtain_dep ⟨g,eg,lg⟩ := it_comp_elementary_l Z (cone.elementary i l c X R il ic mx) ret
    obtain_dep ⟨f,ef,ug⟩ := it_comp_elementary_l Z eu eg
    have spec x y : Rd_entry_d x y f ↔ ∃ a b, Rd_entry_d a x s ∧ Rd_entry_d a b l ∧ Rd_entry_d b y η :=
      (ug.2 x y).trans (exists_congr fun a => (and_congr (inv x a) (lg.2 a y)).trans
        ⟨fun ⟨ax,b,ab,by₀⟩ => ⟨b,ax,ab,by₀⟩,fun ⟨b,ax,ab,by₀⟩ => ⟨ax,b,ab,by₀⟩⟩)
    refine_pack ⟨Y,a,T,f,iso,my,es,ef,⟨ef.1.1.1.1,s,l,is,il,spec⟩,g,eg,lg,eg.1.1.1.1,fun x y => ⟨?_,?_⟩⟩
    · intro xy
      obtain_dep ⟨z,_,xz⟩ := es.1.1.2.2 x (eg.1.1.input_mem_of_pairMember xy)
      exact ⟨z,xz,(ug.2 z y).mpr ⟨x,(inv z x).mpr xz,xy⟩⟩
    · rintro ⟨z,xz,zy⟩
      obtain_dep ⟨w,zw,wy⟩ := (ug.2 z y).mp zy
      exact es.1.2 x w z xz ((inv z w).mp zw) ▸ wy
  have unique i f g (hf : Nm_branch_leg_d C P η i f) (hg : Nm_branch_leg_d C P η i g) : f = g := by
    obtain_dep ⟨rf,s,l,is,il,fs⟩ := hf
    obtain_dep ⟨rg,t,u,it,iu,gs⟩ := hg
    have st := cfn.2 i t s it is
    have lu := cone.function.2 i u l iu il
    subst t u
    exact (show M.IsSetRelation I f from rf).eq_of_pairMember_iff Z.1 rg
      (fun x y => (fs x y).trans (gs x y).symm)
  let ρ : Env M 3 := ⟨Fin.cases C (Fin.cases P (fun _ => η)),fun _ => B⟩
  let φ : BinarySchema 3 :=
    { code := closedₛ nm_branch_leg_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest }
  have sat i f : φ.denote ρ i f ↔ Nm_branch_leg_d C P η i f := readₛ nm_branch_leg_sat_l Z.1 ..
  have total i (hi : M.mem i B) : ∃ f, φ.denote ρ i f := by
    obtain_dep ⟨c,X,R,ic,mx⟩ := tree.model_l Z (inside i hi)
    obtain_dep ⟨s,is⟩ := (cdom i).mp (inside i hi)
    obtain_dep ⟨l,il⟩ := (cone.domain i).mp hi
    obtain_dep ⟨_,_,_,f,_,_,_,_,step,_⟩ := row i s l c X R is il ic mx
    exact ⟨f,(sat i f).mpr step⟩
  have unq i (_ : M.mem i B) f g (hf : φ.denote ρ i f) (hg : φ.denote ρ i g) :=
    unique i f g ((sat i f).mp hf) ((sat i g).mp hg)
  obtain_dep ⟨A,range⟩ := ZF.exists_functionalImageOn Z φ ρ B total unq
  obtain_dep ⟨F,fn,spec⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ total unq
    (fun i f hi hf => (range f).mpr ⟨i,hi,hf⟩)
  refine ⟨F,fn.1,fn.2.1,fun i f => (spec i f).trans (and_congr_right fun _ => sat i f),?_⟩
  intro i f s l c X R if₀ is il ic mx
  obtain_dep ⟨Y,a,T,g,iso,my,es,eg,step,rest⟩ := row i s l c X R is il ic mx
  have eq := unique i g f step ((sat i f).mp ((spec i f).mp if₀).2)
  exact_pack ⟨Y,a,T,iso,my,es,eq ▸ eg,eq ▸ rest⟩

end YesMetaZFC.SetTheory.LargeCardinal
