import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDiagramReading
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateQuotientSubsets

/-! # 在旧域上解释整份高层结构

原子图只读三个固定列。合法名字可以重名，量词由内部公式的商解释消去。
当输入本身在旧层里时，统一用零号名字，所以子集的自由坐标不变。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (tu : M.TransitiveSet U) (dst : Spred_d I e U E S)
local_alias "N₀" => smdl_structure_l I (R := S) dst.1.2.1
include tu dst

private theoremₛ rnm_answer_formula_l {d} (t a b : Fin d) :
    ∃ φ : Formula 1 d, φ.FreeClosed ∧ ∀ η : Env N₀ d,
      Formula.satisfies η φ ↔ Rnm_answer_d E (η.bound t).val (η.bound a).val (η.bound b).val := by
  let tag := rd_triple0_m .newest (.bound t.succ) (.bound a.succ) (.bound b.succ)
  have ct : tag.FreeClosed := by simp -implicitDefEqProofs [tag]
  have dt : tag.IsDelta0 := rd_triple0_delta_l ..
  refine ⟨.existsE (.conj (.mem .newest .newest) (pr_base_m tag)),⟨⟨rfl,rfl⟩,pr_base_closed_l _ ct⟩,?_⟩
  intro η
  have row (w : N₀.Domain) :
      Formula.satisfies (η.push w) (.conj (.mem .newest .newest) (pr_base_m tag)) ↔
        M.mem w.val E ∧ Rd_triple_d w.val (η.bound t).val (η.bound a).val (η.bound b).val :=
    (Formula.satisfies_conj_iff ..).trans (and_congr
      ((Formula.satisfies_mem_iff ..).trans (spred_read_l I k dst w.val w.val).1)
      ((pr_base_sat_l I k dst tu _ _ dt).trans
        (rd_triple0_sat_l Z.1 _ .newest (.bound t.succ) (.bound a.succ) (.bound b.succ))))
  rw [Formula.satisfies_exists_iff]
  exact ⟨fun ⟨w,h⟩ => ⟨_,(row w).mp h⟩,fun ⟨w,we,tag⟩ => ⟨⟨w,dst.2.1 _ we⟩,(row _).mpr ⟨we,tag⟩⟩⟩

variable (cu : Rd_closed_d U) (ux : M.MemberSubset U X) (hs : Spred_d I c X B R)
    (diag : Rnm_diagram_d k U X B p E)
    (gen : ∀ y, M.mem y X → ∃ w, M.mem w U ∧ Rnm_name_d k X B p w y)
local_alias "N₁" => smdl_structure_l I (R := R) hs.1.2.1
include cu ux hs diag gen

theoremₛ Rnm_diagram_d.quotient_l :
    ∃ (D : UnarySchema 3) (G : BinarySchema 3) (σ : Env N₀ 3),
      Iq_read_d (N := N₁) D G σ (fun w y => Rnm_name_d k X B p w.val y.val) := by
  obtain_dep ⟨u,uu⟩ := dst.1.2.1
  obtain_dep ⟨i,iu,zero⟩ := cu.numeral_l k uu 0
  obtain_dep ⟨j,ju,one⟩ := cu.numeral_l k uu 1
  obtain_dep ⟨t,tt,two⟩ := cu.numeral_l k uu 2
  let σ : Env N₀ 3 := ⟨fun r => [⟨i,iu⟩,⟨j,ju⟩,⟨t,tt⟩].get r,fun _ => ⟨u,uu⟩⟩
  obtain ⟨a,ca,yes⟩ := rnm_answer_formula_l Z tu dst (d := 4) 1 0 0
  obtain ⟨b,cb,bad⟩ := rnm_answer_formula_l Z tu dst (d := 4) 2 0 0
  obtain ⟨g,cg,edge⟩ := rnm_answer_formula_l Z tu dst (d := 5) 4 1 0
  have cd : (a.conj b.neg).FreeClosed := ⟨ca,cb⟩
  refine ⟨⟨closedₛ[cd] (a.conj b.neg)⟩,⟨closedₛ[cg] g⟩,σ,?_,?_,?_⟩
  · intro w
    simp only [schema_read,Formula.satisfies_conj_iff,Formula.satisfies_neg_iff,yes,bad]
    apply (diag.domain_l cu ux iu zero ju one w.property).trans
    exact ⟨fun ⟨y,yx,h⟩ => ⟨⟨y,yx⟩,h⟩,fun ⟨y,h⟩ => ⟨y.val,y.property,h⟩⟩
  · intro y
    obtain_dep ⟨w,wu,h⟩ := gen y.val y.property
    exact ⟨⟨w,wu⟩,h⟩
  · intro a b y z hy hz
    simp only [schema_read]
    exact (edge ((σ.push a).push b)).trans ((diag.edge_l cu ux tt two a.property b.property
      y.property z.property hy hz).trans ((hs.2.2 y.val z.val).trans
        ((and_iff_right y.property).trans (and_iff_right z.property))).symm)

theoremₛ Rnm_diagram_d.subset_l (hw : M.IsOmega ω) (tr : M.TransitiveSet X) (du : M.MemberSubset D U)
    (defW : Ra_def_subset_d I ω c X D W) : Ra_def_subset_d I ω e U D W := by
  obtain ⟨d,g,σ,read⟩ := diag.quotient_l Z tu dst cu ux hs gen
  obtainₛ J,rel,code := ⟪u,x ∈ X | Rnm_name_d(X,B,p,u,x)⟫ using I
  have same (w : N₀.Domain) (y : N₁.Domain) :
      M.PairMember I w.val y.val J ↔ Rnm_name_d k X B p w.val y.val :=
    (code _ _).trans ⟨fun h => h.2.2,fun h => ⟨ux _ w.property,y.property,h⟩⟩
  have diagram : Iq_read_d (N := N₁) d g σ (fun w y => M.PairMember I w.val y.val J) :=
    ⟨fun w => (read.domain w).trans (exists_congr fun y => (same w y).symm),
      fun y => (read.onto y).imp fun w => (same w y).mpr,
      fun _ _ _ _ a b => read.edge ((same _ _).mp a) ((same _ _).mp b)⟩
  obtain_dep ⟨u,uu⟩ := dst.1.2.1
  obtain_dep ⟨i,iu,zero⟩ := cu.numeral_l k uu 0
  let φ : Formula 1 4 := kpair0_m .newest (.bound 2) (.bound 1)
  have cf : (pr_base_m φ).FreeClosed := pr_base_closed_l _ (kpair0_m_freeClosed _ _ _ rfl rfl rfl)
  let ψ : BinarySchema 2 := ⟨closedₛ[cf] (pr_base_m φ)⟩
  let η : Env N₀ 2 := ⟨fun _ => ⟨i,iu⟩,fun _ => ⟨i,iu⟩⟩
  have col (x w : N₀.Domain) : ψ.denote η x w ↔ KPair_d M w.val i x.val := by
    simp only [ψ,schema_read]
    exact (pr_base_sat_l I k dst tu ((η.push x).push w) φ (kpair0_delta_l ..)).trans
      (kpair0_sat_l Z.1 _ .newest (.bound 2) (.bound 1))
  have dx : M.MemberSubset D X := fun x h => ux _ (du x h)
  apply defW.quotient_l I Z hw hs dst.1 diagram tr dx du ψ η
  intro x xd
  obtain_dep ⟨w,wu,tag⟩ := cu.pair_l k iu (du x xd)
  exact ⟨⟨⟨w,wu⟩,(col _ _).mpr tag⟩,fun v h => (same v ⟨x,dx _ xd⟩).mpr
    (Ra_tag_d.literal_l k ⟨i,ux i iu,zero,(col _ v).mp h⟩)⟩

end YesMetaZFC.SetTheory.InnerModel
