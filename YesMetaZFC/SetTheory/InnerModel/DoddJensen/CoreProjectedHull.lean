import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreWindowProjection
import YesMetaZFC.Model.SetTheory.Embedding.ElementaryRange

/-! # 投影壳仍是初等子结构

原坍塌载体有原像时，把中间图限制在这个原像上，再与原逆坍塌复合。
复合图的值域正是按号码截取的壳。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ ν τ P E H q X Y U B Q i n f j G T d V S Z₀ z : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "L" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (h : Dj_embedding_d k ω E H q)
  (p : Dj_projected_d q X Y)
include hw h p

theoremₛ Dj_projected_d.elementary_l {a c r}
    (model : Smem_d I d V S) (code : Dj_hull_code_d k ω X V d U f j)
    (src : Smem_d I c a r) (truth : Dj_small_truth_d k ω a E)
    (au : Rd_entry_d a U q) :
    ∃ b R, Ssub_d I d b V S Y R ∧ Selem_d I ω d b := by
  obtain_dep ⟨te,th,_,_,_,_,left,right,map⟩ := h
  obtain_dep ⟨u,T,mid,up⟩ := code.elementary
  obtain_dep ⟨g,res,low⟩ := truth.restrict_l Z hw te th left right map au src mid
  obtain_dep ⟨m,elem,comp⟩ := smap_comp_l I Z low up
  apply elem.range_l I Z hw src.1 model.1
  intro z
  rw [p z]
  constructor
  · rintro ⟨zx,x,y,zx',yx⟩
    have xu := code.inverse.1.1.input_mem_of_pairMember ((code.entry_l Z).mpr ⟨zx,zx'⟩)
    have ya := (map.member_l I Z hw left right yx au).mpr xu
    exact ⟨y,(comp y z).mpr ⟨ya,x,(res.2 y x).mpr ⟨ya,yx⟩,(code.entry_l Z).mpr ⟨zx,zx'⟩⟩⟩
  · rintro ⟨y,yz⟩
    obtain_dep ⟨_,x,yx,xz⟩ := (comp y z).mp yz
    obtain ⟨zx,cx⟩ := (code.entry_l Z).mp xz
    exact ⟨zx,x,y,cx,((res.2 y x).mp yx).2⟩

omit hw h p in
include Z in
theoremₛ dj_projected_fix_l (tv : M.TransitiveSet ν)
    (sub : M.MemberSubset ν X) (yv : M.mem z ν) :
    Mc_value_d X z z := by
  obtain_dep ⟨x,zx⟩ := mc_value_exists_l L X z
  exact (mc_fixed_transitive_l L tv sub yv zx).symm ▸ zx

theoremₛ Dj_projected_d.base_l (tv : M.TransitiveSet ν)
    (sub : M.MemberSubset ν X) (vx : M.mem ν X)
    (kn : Rd_entry_d κ ν q) (fix : ∀ u, M.mem u κ → Rd_entry_d u u q) :
    M.mem ν Y ∧ M.MemberSubset κ Y ∧ ∀ z, M.mem z Y → M.mem z ν → M.mem z κ := by
  obtain_dep ⟨te,_,_,_,_,_,src,dst,map⟩ := h
  obtain_dep ⟨a,va⟩ := mc_value_exists_l L X ν
  have eq := mc_fixed_subset_l L tv sub (fun _ h => h) va
  subst a
  refine ⟨(p ν).mpr ⟨vx,ν,κ,va,kn⟩,?_,?_⟩
  · intro u uk
    have un := (map.member_l I Z hw src dst (fix u uk) kn).mp uk
    exact (p u).mpr ⟨sub u un,u,u,dj_projected_fix_l Z tv sub un,fix u uk⟩
  intro z zy zn
  obtain_dep ⟨_,a,y,za,ya⟩ := (p z).mp zy
  obtain rfl := mc_value_unique_l L (dj_projected_fix_l Z tv sub zn) za
  have yk := (map.member_l I Z hw src dst ya kn).mpr zn
  exact map.1.1.1.2 y y z (fix y yk) ya ▸ yk

omit h in
theoremₛ Dj_projected_d.relation_l (tv : M.TransitiveSet V) (model : Smem_d I d V S)
    (code : Dj_hull_code_d k ω X V d U f j) (vn : M.TransitiveSet ν)
    (sub : M.MemberSubset ν X) (vx : M.mem ν X)
    (zy : M.mem z Y) (rel : M.IsSetRelationOn I z ν) : ∃ x, Rd_entry_d x z q := by
  obtain_dep ⟨zx,u,x,zu,xu⟩ := (p z).mp zy
  have uz := (code.entry_l Z).mpr ⟨zx,zu⟩
  obtain_dep ⟨a,R,src,map⟩ := code.elementary
  have point y (yn : M.mem y ν) :=
    (code.entry_l Z).mpr ⟨sub y yn,dj_projected_fix_l Z vn sub yn⟩
  obtain_dep ⟨b,nb⟩ := mc_value_exists_l L X ν
  have eq := mc_fixed_subset_l L vn sub (fun _ h => h) nb
  subst b
  have zz := map.relation_preimage_l Z hw code.trans tv src model
    ((code.entry_l Z).mpr ⟨vx,nb⟩) point uz rel
  exact ⟨x,zz ▸ xu⟩

omit p in
theoremₛ Dj_embedding_d.matrix_l (kn : Rd_entry_d κ ν q)
    (fix : ∀ x, M.mem x κ → Rd_entry_d x x q)
    {R S} (rs : Rd_entry_d R S q) (rel : M.IsSetRelationOn I S ν) :
    ∀ u, M.mem u R ↔ M.mem u S ∧ ∃ x, M.mem x κ ∧ ∃ y, M.mem y κ ∧ KPair_d M u x y := by
  obtain_dep ⟨te,th,_,_,_,_,src,dst,map⟩ := h
  intro u
  constructor
  · intro ur
    obtain_dep ⟨v,_,uv⟩ := map.1.1.2.2 u (te R (map.1.1.input_mem_of_pairMember rs) u ur)
    have vs := (map.member_l I Z hw src dst uv rs).mp ur
    obtain_dep ⟨x,y,pair⟩ := rel.1 v vs
    obtain ⟨xn,yn⟩ := rel.2 x y ⟨v,pair,vs⟩
    obtain_dep ⟨i,l,_,_,tag,ix,ly⟩ := map.kpair_preimage_l Z hw te th src dst uv pair
    have ik := (map.member_l I Z hw src dst ix kn).mpr xn
    have lk := (map.member_l I Z hw src dst ly kn).mpr yn
    have uu := map.fixed_pair_l Z hw te th src dst (map.1.1.input_mem_of_pairMember uv) tag
      (fix i ik) (fix l lk)
    exact ⟨map.1.1.1.2 _ _ _ uv uu ▸ vs,i,ik,l,lk,tag⟩
  · rintro ⟨us,x,xk,y,yk,tag⟩
    obtain_dep ⟨v,pair,vr⟩ := (map.entry_l Z hw te th src dst (fix x xk) (fix y yk) rs).mpr
      ⟨u,tag,us⟩
    exact I.unique pair tag ▸ vr

end YesMetaZFC.SetTheory.InnerModel
