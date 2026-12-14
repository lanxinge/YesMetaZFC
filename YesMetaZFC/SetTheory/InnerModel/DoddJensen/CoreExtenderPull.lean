import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderTable

/-! # 坐标不变的下降链回拉

只需每个上方代表函数都有原像。两张图可在函数值域上完全不同，比较结果
仍由它们在指标方块上的一致性决定。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ ν δ α β B j r s f g F G U V E H R S ξ η θ τ P Q T A D : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (m : Lr_map_d k ω B j [])
  (left : Dj_frame_d k κ E δ D r) (right : Dj_frame_d k ν H δ A s)
  (h : Dj_compatible_d k ν r s j)
  (kn : Rd_entry_d κ ν j) (ab : Rd_entry_d α β j)
include hw m left right h kn ab

omit hw left right h kn ab in
theoremₛ dj_preimage_rows_l {L} (fn : Fn0_d ω L F)
    (hit : ∀ i f, Rd_entry_d i f F → ∃ g, Rd_entry_d g f j) :
    ∃ G, Fn0_d ω B G ∧ ∀ i g, Rd_entry_d i g G → ∃ f, Rd_entry_d i f F ∧ Rd_entry_d g f j := by
  obtainₛ G,gn,read := ⟪i ∈ ω ↦ g ∈ B | ∃ f, rd_entry0_sat_l(i,f,F) ∧ rd_entry0_sat_l(g,f,j)⟫ using I
  case total =>
    intro i iw
    obtain_dep ⟨f,_,if'⟩ := fn.2.1 i iw
    obtain_dep ⟨g,gf⟩ := hit i f if'
    exact ⟨g,f,if',gf⟩
  case unique =>
    rintro i _ x y ⟨f,if',xf⟩ ⟨g,ig,yg⟩
    obtain rfl := (fn0_function_l k fn).1.2 _ _ _ if' ig
    exact m.inj_l xf yg
  case bound =>
    rintro _ _ _ ⟨_,_,gf⟩
    exact m.src_l gf
  exact ⟨G,fn0_of_function_l k gn,fun i g ig => ((read i g).mp ig).2⟩

theoremₛ Dj_compatible_d.pull_l
    (chain : Dj_long_chain_d k ω ν s δ β F T)
    (hit : ∀ i f, Rd_entry_d i f F → ∃ g, Rd_entry_d g f j ∧ Dj_core_d k ω g ∧ Dj_built_d k ω α S g) :
    Dj_local_desc_d k ω κ r α S δ := by
  obtain_dep ⟨_,_,_,_,_,tr,src,dst,map,_⟩ := m.graph
  obtain_dep ⟨L,fn⟩ := chain.2.1
  obtain_dep ⟨G,gn,pre⟩ := dj_preimage_rows_l Z m fn
    (fun i f edge => (hit i f edge).imp fun _ h => h.1)
  have row i g (ig : Rd_entry_d i g G) :
      (Dj_core_d k ω g ∧ Fn0_d κ α g) ∧ Dj_built_d k ω α S g := by
    obtain_dep ⟨f,if',gf⟩ := pre i g ig
    obtain_dep ⟨u,uf,cu,built⟩ := hit i f if'
    obtain rfl := m.inj_l gf uf
    exact ⟨⟨cu,(map.function_l Z hw m.trans tr src dst kn ab gf).mpr (chain.2.2.1 i f if').2⟩,built⟩
  refine ⟨G,T,⟨chain.1,⟨B,gn⟩,fun i g ig => (row i g ig).1,?_⟩,
    fun i g ig => (row i g ig).2⟩
  intro i n a b x y step ia nb ix ny
  obtain_dep ⟨f,if',af⟩ := pre i a ia
  obtain_dep ⟨g,ng,bg⟩ := pre n b nb
  exact (h.compare_l Z hw m left right kn ab bg af (chain.2.2.1 n g ng).2 (chain.2.2.1 i f if').2
    (chain.1.bound_l ny).2 (chain.1.bound_l ix).2).mpr
    (chain.2.2.2 i n f g x y step if' ng ix ny)

omit hw m left h kn ab in
theoremₛ Dj_term_lt_d.fixed_l (fix : ∀ i, M.mem i ν → Rd_entry_d i i s)
    (fn : Fn0_d ν β f) (gn : Fn0_d ν β g)
    {x y} (ix : Rd_entry_d ξ x f) (iy : Rd_entry_d η y g)
    (lt : Dj_term_lt_d ν s f ξ g η) : M.mem x y := by
  obtain_dep ⟨R,S,rs,xy,less⟩ := lt
  have xn := (fn.bound_l ix).1
  have yn := (gn.bound_l iy).1
  let φ := rd_entry0_m (.newest : Term 3) (.bound 1) (.bound 2)
  let ρ (t : M.Domain) : Env M 3 := ⟨Fin.cases ξ (Fin.cases η (fun _ => t)),fun _ => ξ⟩
  have sat t : Formula.satisfies (ρ t) φ ↔ Rd_entry_d ξ η t := rd_entry0_sat_l Z.1 ..
  have law := right.delta (p := φ) (rd_entry0_delta_l ..) (by simp -implicitDefEqProofs [φ])
    (ρ R) (ρ S) (Fin.cases (fix ξ xn) (Fin.cases (fix η yn) (fun _ => rs)))
  exact (dj_apply_iff_l fn gn ix iy M.mem).mp
    (less ξ xn η yn ((sat R).mp (law.mpr ((sat S).mpr xy))))

/-- 一旦局部支撑低于 ν，就能在上方函数的真实值中取极小元。 -/
theoremₛ Dj_compatible_d.exclude_l {b}
    (fix : ∀ i, M.mem i ν → Rd_entry_d i i s) (nd : M.MemberSubset ν δ)
    (inside : ∀ x, Dj_built_d k ω α S x → M.mem x B) (bn : M.MemberSubset b ν) :
    ¬ Dj_local_desc_d k ω κ r α S b := by
  rintro ⟨G,T,⟨tn,⟨L,gn⟩,rows,less⟩,built⟩
  obtain_dep ⟨_,_,_,V,_,tr,src,dst,map,_⟩ := m.graph
  have row {i g f} (ig : Rd_entry_d i g G) (gf : Rd_entry_d g f j) :=
    (map.function_l Z hw m.trans tr src dst kn ab gf).mp (rows i g ig).2
  obtainₛ W,read := ⟪x ∈ β | ∃ i ∈ ω, ∃ g ∈ L, ∃ u ∈ b, ∃ f ∈ V, rd_entry0_sat_l(i,g,G) ∧
    rd_entry0_sat_l(i,u,T) ∧ rd_entry0_sat_l(g,f,j) ∧ rd_entry0_sat_l(u,x,f)⟫
  have values i (iw : M.mem i ω) : ∃ x g u f, M.mem x W ∧ Rd_entry_d i g G ∧ Rd_entry_d i u T ∧
      Rd_entry_d g f j ∧ Rd_entry_d u x f := by
    obtain_dep ⟨g,gl,ig⟩ := gn.2.1 i iw
    obtain_dep ⟨u,ub,iu⟩ := tn.2.1 i iw
    obtain_dep ⟨f,fv,gf⟩ := map.1.1.2.2 g (inside g (built i g ig))
    obtain_dep ⟨x,xb,ux⟩ := (row ig gf).2.1 u (bn u ub)
    exact ⟨x,g,u,f,(read x).mpr ⟨xb,i,iw,g,gl,u,ub,f,fv,ig,iu,gf,ux⟩,ig,iu,gf,ux⟩
  obtain_dep ⟨o,_,ow⟩ := hw.1.1
  obtain_dep ⟨z,_,_,_,zw,_⟩ := values o ow
  obtain_dep ⟨x,xw,min⟩ := KP.mem_minimal_exists_d k (show ∃ y, M.mem y W from ⟨z,zw⟩)
  obtain_dep ⟨_,i,iw,f,_,u,ub,p,_,if',iu,fp,ux⟩ := (read x).mp xw
  obtain_dep ⟨l,step,lw⟩ := hw.1.2 i iw
  obtain_dep ⟨y,g,v,q,yw,lg,lv,gq,vy⟩ := values l lw
  have lt := (h.compare_l Z hw m left right kn ab gq fp (row lg gq) (row if' fp)
    (nd v (bn v (tn.bound_l lv).2)) (nd u (bn u ub))).mp (less i l f g u v step if' lg iu lv)
  exact min y yw (lt.fixed_l Z right fix (row lg gq) (row if' fp) vy ux)

end YesMetaZFC.SetTheory.InnerModel
