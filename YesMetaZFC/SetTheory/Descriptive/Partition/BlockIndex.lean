import YesMetaZFC.SetTheory.Descriptive.Partition.Ladders
import YesMetaZFC.SetTheory.Card.Arithmetic.Equinumerosity
open scoped YesMetaZFC.Tactic.Slim

/-! # 按递增序列逐块展开行地址 -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

set_predicate Kp_inc_d / kp_inc_m (X Y f) in M :=
  ⟪Fn0_d(X,Y,f) ∧ ∀ i j a b, Rd_entry_d(i,a,f) → Rd_entry_d(j,b,f) → i ∈ j → a ∈ b⟫

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Kv_cell_d / kv_cell_m (μ τ s n i) in M using J :=
  ⟪s ∈ τ ∧ n ∈ μ ∧ ∃ p, ordMul(p,μ,s) ∧ ordAdd(i,p,n)⟫

variable {μ τ γ s n i : M.Domain} (om : M.IsOrdinal μ) (ot : M.IsOrdinal τ)
    (mult : M.IsOrdinalMultiplication I γ μ τ)
include om ot

include mult in
theoremₛ kv_row_l (hi : M.mem i γ) : ∃ s n, Kv_cell_d I μ τ s n i := by
  obtain ⟨s,hs,p,prod,n,hn,add⟩ := (ZF.ordinalMultiplication_mem_iff Z I om ot mult).mp hi
  exact ⟨s,n,hs,hn,p,prod,add⟩

theoremₛ kv_cell_l (hs : M.mem s τ) (hn : M.mem n μ) : ∃ i, Kv_cell_d I μ τ s n i := by
  obtain ⟨p,prod,_⟩ := ZF.ordinalMultiplication_existsUnique Z I μ (ot.mem hs)
  obtain ⟨i,add,_⟩ := ZF.ordinalAddition_existsUnique Z I p (om.mem hn)
  exact ⟨i,hs,hn,p,prod,add⟩

include mult in
theoremₛ Kv_cell_d.mem_l (cell : Kv_cell_d I μ τ s n i) : M.mem i γ := by
  obtain ⟨hs,hn,p,prod,add⟩ := cell
  exact (ZF.ordinalMultiplication_mem_iff Z I om ot mult).mpr ⟨s,hs,p,prod,n,hn,add⟩

theoremₛ Kv_cell_d.same_l {s' n'} (a : Kv_cell_d I μ τ s n i) (b : Kv_cell_d I μ τ s' n' i) :
    s = s' ∧ n = n' := by
  obtain ⟨hs,hn,p,prod,add⟩ := a
  obtain ⟨hs',hn',q,prod',add'⟩ := b
  exact ZF.ordinalMultiplication_block_coordinates_unique Z I om ⟨n,hn⟩ (ot.mem hs) (ot.mem hs')
    prod prod' hn hn' add add'

theoremₛ Kv_cell_d.compare_l {s' n' j} (a : Kv_cell_d I μ τ s n i) (b : Kv_cell_d I μ τ s' n' j) :
    M.mem i j ↔ M.mem s s' ∨ s = s' ∧ M.mem n n' := by
  obtain ⟨hs,hn,p,prod,add⟩ := a
  obtain ⟨hs',hn',q,prod',add'⟩ := b
  exact ZF.ordinalMultiplication_block_values_mem_iff Z I om ⟨n,hn⟩ (ot.mem hs) (ot.mem hs')
    prod prod' hn hn' add add'

end YesMetaZFC.SetTheory.Descriptive

namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Kv_line_d / kv_line_m (ω τ δ m f i t) in M using J :=
  ⟪∃ s n h g, Kv_cell_d(ω,τ,s,n,i) ∧ Rd_entry_d(s,h,f) ∧ Kl_block_d(ω,δ,m,h,g) ∧ Rd_entry_d(n,t,g)⟫

variable {ω τ γ δ m H f : M.Domain} (hw : M.IsOmega ω) (ot : M.IsOrdinal τ)
    (mult : M.IsOrdinalMultiplication I γ ω τ) (jump : Kp_jump_d I δ m)
    (family : Kl_family_d I ω δ m H) (inc : Kp_inc_d τ H f)
include hw ot jump

theoremₛ Kv_line_d.unique_l {i a b} (fn : Fn0_d τ H f)
    (u : Kv_line_d I ω τ δ m f i a) (v : Kv_line_d I ω τ δ m f i b) : a = b := by
  obtain ⟨s,n,h,g,c,sh,blk,na⟩ := u
  obtain ⟨s',n',h',g',c',sh',blk',nb⟩ := v
  obtain ⟨rfl,rfl⟩ := c.same_l Z (hw.isOrdinal k) ot c'
  obtain rfl := (fn0_function_l k fn).1.2 s h h' sh sh'
  obtain rfl := blk.unique_l Z hw jump blk'
  obtain ⟨_,_,it,_⟩ := id blk
  exact it.1.1.1.2 n a b na nb

include mult family inc in
theoremₛ kv_flatten_l : ∃ p, M.IsSetFunctionFromTo I p γ δ ∧
    ∀ i t, Rd_entry_d i t p ↔ Kv_line_d I ω τ δ m f i t := by
  obtainₛ (point) p,fn,read := ⟪i ∈ γ ↦ t ∈ δ | Kv_line_d(ω,τ,δ,m,f,i,t)⟫ using I
  case value =>
    intro i hi
    obtain ⟨s,n,c⟩ := kv_row_l Z (hw.isOrdinal k) ot mult hi
    obtain ⟨h,hh,sh⟩ := inc.1.2.1 _ c.1
    obtain ⟨g,blk⟩ := family.block h hh
    obtain ⟨_,_,it,_⟩ := id blk
    obtain ⟨t,ht,nt⟩ := it.1.1.2.2 _ c.2.1
    have u : Kv_line_d I ω τ δ m f i t := ⟨s,n,h,g,c,sh,blk,nt⟩
    exact ⟨t,ht,u,fun _ => u.unique_l Z hw ot jump inc.1⟩
  refine ⟨p,fn,fun i t => (read i t).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain ⟨_,_,_,_,c,_⟩ := h
  exact c.mem_l Z (hw.isOrdinal k) ot mult

include inc family in
theoremₛ Kv_line_d.increasing_l {i j a b}
    (u : Kv_line_d I ω τ δ m f i a) (v : Kv_line_d I ω τ δ m f j b) (ij : M.mem i j) : M.mem a b := by
  obtain ⟨s,n,h,g,c,sh,blk,na⟩ := u
  obtain ⟨t,l,q,w,e,tq,blk',lb⟩ := v
  obtain ⟨_,_,it,_⟩ := id blk
  obtain ⟨_,_,jt,_⟩ := id blk'
  rcases (c.compare_l Z (hw.isOrdinal k) ot e).mp ij with st | ⟨rfl,nl⟩
  · exact jt.separate_l Z hw jump (family.sub _ (inc.1.bound_l sh).2)
      (inc.2 s t h q sh tq st) blk lb a (it.lt_l Z hw jump na)
  · obtain rfl := (fn0_function_l k inc.1).1.2 s h q sh tq
    obtain rfl := blk.unique_l Z hw jump blk'
    exact (it.prefix_l Z hw jump lb).2 _ nl _ na

end YesMetaZFC.SetTheory.Descriptive
