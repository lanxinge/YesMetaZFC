import YesMetaZFC.SetTheory.LargeCardinal.Iteration.ConeRigidity
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.CopyBranchLimit
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.CopyAlignment
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Padding

/-! # 极限延伸中的传递锥和整枝交换 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d f g P i x A V H D F u α : M.Domain}
variable {B Q T U W G σ π O C z τ v y δ : M.Domain}
variable {F' G' K' O' P' R' U' V' c' δ' : M.Domain}

/-- 对整条枝要求两端的实际投影和复制历史交换。 -/
def Ilc_commutes_d (ω H F F' σ : M.Domain) : Prop :=
  ∀ ⦃i X A π z W α f g x y u v⦄, Ic_at_d H i X A π z W α →
    It_map_d F i ω f → It_map_d F' i ω g →
    Rd_entry_d x y f → Rd_entry_d x u π → Rd_entry_d u v g → Rd_entry_d y v σ

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 极限延伸可以使用同一枝上独立产生的传递锥。末站编码和全部投影都确定。 -/
theoremₛ It_limit_extension_d.terminal_l (graph : It_diagram_d I ω α T O G)
    (branch : It_branch_d α T B) (ext : It_limit_extension_d Z ω c α T O G R B δ U V F)
    (cone : It_cone_d I ω B O G d Y S P) (my : Smem_d I d Y S) (ty : M.TransitiveSet Y) :
    Rd_entry_d α d V ∧ ∀ i f, M.mem i α → (It_map_d F i α f ↔ Rd_entry_d i f P) := by
  haveₛ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,mx,tx,old,read,legs⟩ := ext.limit
  obtain ⟨rfl,rfl⟩ := cone.rigidity_l Z ext.tree.omega graph branch old my ty mx tx
  obtain ⟨rfl,rfl⟩ := smem_unique_l I Z.1 my mx
  exact ⟨(read _ _).mpr (.inr ⟨rfl,rfl⟩),legs⟩

variable (src : It_tree_d Z ω c ω T O G R)
    (hist : Ic_history_d Z ω T O G R K' ω H T O' G')
    (left : It_limit_extension_d Z ω c ω T O G R B δ U V F)
    (right : It_limit_extension_d Z ω c' ω T O' G' R' B δ' U' V' F')
include Z src hist left right

/-- 对每个源元素，取任一旧站代表，经历史图和工作侧投影后便给出唯一值。
唯一性不需要假定两张待比较的图有初等性。 -/
theoremₛ Ilc_commutes_d.unique_l
    (branch : It_branch_d ω T B) (cone : It_cone_d I ω B O G d Y S P)
    (my : Smem_d I d Y S) (ty : M.TransitiveSet Y)
    (cone' : It_cone_d I ω B O' G' e W Q P') (mw : Smem_d I e W Q) (tw : M.TransitiveSet W)
    (fn : M.IsSetFunctionFromTo I σ Y A) (other : M.IsSetFunctionFromTo I τ Y D)
    (one : Ilc_commutes_d ω H F F' σ) (two : Ilc_commutes_d ω H F F' τ) : σ = τ := by
  have first := (left.terminal_l Z src.diagram branch cone my ty).2
  have last := (right.terminal_l Z hist.diagram branch cone' mw tw).2
  apply (fn0_of_function_l k fn).ext_l Z.1 (fn0_of_function_l k other)
  intro y yy
  haveₛ⟨i,f,x,fi,xy⟩ := cone.cover _ yy
  have ib := (cone.domain i).mpr ⟨f,fi⟩
  have iw := branch.subset i ib
  haveₛ⟨g,gi⟩ := (cone'.domain i).mp ib
  haveₛ⟨_,_,C,π,_,_,_,at',ic,ie,_,_,_,_,_,_,mx,_,me,_,model,cu,_,_,map⟩ := hist.at_l Z iw
  have inx := (cone.elementary _ _ _ _ _ fi ic mx).1.1.input_mem_of_pairMember xy
  chaseₛ [map.1] at x as ⟨u,uc,xu⟩
  have uv := model.source.transitive C cu u uc
  have target := cone'.elementary _ _ _ _ _ gi ie me.1
  chaseₛ [target.1] at u as ⟨v,_,image⟩
  have fi' := (first _ _ iw).mpr fi
  have gi' := (last _ _ iw).mpr gi
  exact ⟨v,one at' fi' gi' xy xu image,two at' fi' gi' xy xu image⟩

end YesMetaZFC.SetTheory.LargeCardinal
