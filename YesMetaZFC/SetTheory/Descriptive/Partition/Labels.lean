import YesMetaZFC.SetTheory.Descriptive.Partition.Extend
import YesMetaZFC.SetTheory.Collapse.RelationSequence
open scoped YesMetaZFC.Tactic.Slim

/-! # 截面标号与齐次序列的相互转换 -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

set_predicate Ko_label_d / ko_label_m (X R A l) in M :=
  ⟪Fn0_d(X,A,l) ∧ ∀ y t a b, Rd_entry_d(y,a,l) → Rd_entry_d(t,b,l) → Rd_entry_d(y,t,R) → a ∈ b⟫

set_predicate Ko_total_d / ko_total_m (Y R) in M :=
  ⟪∀ y ∈ Y, ∀ t ∈ Y, Formula.satisfies_extensionalEq_iff_eq(y,t) ∨ Rd_entry_d(y,t,R) ∨ Rd_entry_d(t,y,R)⟫

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Ko_read_d / ko_read_m (Y H R δ s f l) in M using J :=
  ⟪∃ X g, Ks_slice_d(Y,H,s,X) ∧ Wf_rel_d(X,R) ∧ Wr_d(X,R,g) ∧ Fn0_d(X,δ,l) ∧
    ∀ y i a, Rd_entry_d(y,i,g) → Rd_entry_d(y,a,l) → Rd_entry_d(i,a,f)⟫

variable {S X Y H R s l r A τ δ κ f g α : M.Domain}

theoremₛ Ko_label_d.weaken_l (h : Ko_label_d X R A l) (sub : M.MemberSubset A δ) :
    Ko_label_d X R δ l := ⟨h.1.mono_target_l sub,h.2⟩

include Z in
theoremₛ Ko_label_d.wf_l (h : Ko_label_d X R A l) : Wf_rel_d X R := by
  obtain ⟨_,wf,e⟩ := wf_membership_l Z A
  exact wf_of_map_l Z wf h.1 fun y t a b yt ya tb =>
    (e _ _).mpr ⟨(h.1.bound_l ya).2,(h.1.bound_l tb).2,h.2 y t a b ya tb yt⟩

theoremₛ Ko_read_d.unique_l (fn : Fn0_d τ A f)
    (h : Ko_read_d I Y H R δ s f l) (h' : Ko_read_d I Y H R δ s f r) : l = r := by
  obtain ⟨X,g,slice,wf,rank,fl,read⟩ := h
  obtain ⟨X',g',slice',_,rank',fr,read'⟩ := h'
  obtain rfl := slice.unique_l Z.1 slice'
  obtain rfl := wr_unique_l I Z wf rank rank'
  apply fl.ext_l Z.1 fr
  intro y hy
  obtain ⟨i,yi⟩ := (rank.2.1 y).mp hy
  obtain ⟨a,_,ya⟩ := fl.2.1 y hy
  obtain ⟨b,_,yb⟩ := fr.2.1 y hy
  have eq := (fn0_function_l k fn).1.2 i a b (read y i a yi ya) (read' y i b yi yb)
  exact ⟨a,ya,eq.symm ▸ yb⟩

theoremₛ ko_rank_l (fn : Fn0_d X α g) (rank : Wr_d I X R g) : Ko_label_d X R α g :=
  ⟨fn,fun y t i j yi tj yt => ((rank.2.2 t j tj).2 i).mpr ⟨y,i,(fn.bound_l yi).1,yt,yi,Or.inl rfl⟩⟩

include Z in
theoremₛ ko_compose_l (rank : Ko_label_d X R α g) (inc : Kp_inc_d α A f) :
    ∃ l, Ko_label_d X R A l ∧ ∀ y i a, Rd_entry_d y i g → Rd_entry_d y a l → Rd_entry_d i a f := by
  have fg := fn0_function_l k rank.1
  obtain ⟨l,fl,read⟩ := ZF.exists_compositionFunction Z I fg (fn0_function_l k inc.1)
  have rule y i a (yi : Rd_entry_d y i g) (ya : Rd_entry_d y a l) : Rd_entry_d i a f := by
    obtain ⟨_,j,yj,ja⟩ := (read y a).mp ya
    exact fg.1.2 y j i yj yi ▸ ja
  refine ⟨l,⟨fn0_of_function_l k fl,?_⟩,rule⟩
  intro y t a b ya tb yt
  obtain ⟨_,i,yi,ia⟩ := (read y a).mp ya
  obtain ⟨_,j,tj,jb⟩ := (read t b).mp tb
  exact inc.2 i j a b ia jb (rank.2 y t i j yi tj yt)

include Z in
theoremₛ ko_factor_l (oa : M.IsOrdinal α) (total : Ko_total_d X R)
    (rank : Ko_label_d X R α g) (onto : ∀ i, M.mem i α → ∃ y, M.mem y X ∧ Rd_entry_d y i g)
    (label : Ko_label_d X R A l) :
    ∃ f, Kp_inc_d α A f ∧ ∀ y i a, Rd_entry_d y i g → Rd_entry_d y a l → Rd_entry_d i a f := by
  have fg := fn0_function_l k rank.1
  have fl := fn0_function_l k label.1
  obtainₛ (point) f,fn,read := ⟪i ∈ α ↦ a ∈ A | ∃ y, Rd_entry_d(y,i,g) ∧ Rd_entry_d(y,a,l)⟫ using I
  case value =>
    intro i hi
    obtain ⟨y,hy,yi⟩ := onto i hi
    obtain ⟨a,ha,ya⟩ := label.1.2.1 y hy
    refine ⟨a,ha,⟨y,yi,ya⟩,?_⟩
    rintro b ⟨t,ti,tb⟩
    rcases total y hy t (rank.1.bound_l ti).1 with rfl | yt | ty
    · exact fl.1.2 y a b ya tb
    · exact (KP.mem_irrefl_d k i (rank.2 _ _ _ _ yi ti yt)).elim
    · exact (KP.mem_irrefl_d k i (rank.2 _ _ _ _ ti yi ty)).elim
  refine ⟨f,⟨fn0_of_function_l k fn,?_⟩,fun y i a yi ya => (read i a).mpr ⟨(rank.1.bound_l yi).2,y,yi,ya⟩⟩
  intro i j a b ia jb ij
  obtain ⟨hi,y,yi,ya⟩ := (read i a).mp ia
  obtain ⟨_,t,tj,tb⟩ := (read j b).mp jb
  rcases total y (rank.1.bound_l yi).1 t (rank.1.bound_l tj).1 with rfl | yt | ty
  · exact (KP.mem_irrefl_d k j (fg.1.2 _ _ _ yi tj ▸ ij)).elim
  · exact label.2 _ _ _ _ ya tb yt
  · exact (KP.mem_irrefl_d k i ((oa.mem hi).transitive _ (rank.2 _ _ _ _ tj yi ty) _ ij)).elim

variable (cap : Kp_bound_d I κ δ) (sub : M.MemberSubset A δ) (un : Oc_unbounded_d δ A)
include cap sub un

theoremₛ ko_full_l (ok : M.IsOrdinal κ) (size : M.CardinalLessOrEqual I X κ)
    (wf : Wf_rel_d X R) : ∃ l, Ko_label_d X R A l := by
  obtain ⟨β,p,ob,fn,onto,rank⟩ := wr_exists_l I Z wf
  have small := ZF.ordinal_image_bound_l I Z ok size fn onto
  obtain ⟨h,inc⟩ := (cap.restrict_l Z small).increasing_l Z ob sub un
  obtain ⟨l,label,_⟩ := ko_compose_l Z (ko_rank_l Z (fn0_of_function_l k fn) rank) inc
  exact ⟨l,label⟩

theoremₛ ko_read_l (ot : M.IsOrdinal τ) (size : M.CardinalLessOrEqual I τ κ)
    (total : Ko_total_d Y R) (bound : Ks_bound_d I S Y H R τ) (hs : M.mem s S)
    (slice : Ks_slice_d Y H s X) (label : Ko_label_d X R A l) :
    ∃ f, Kp_inc_d τ A f ∧ Ko_read_d I Y H R δ s f l := by
  have wf := label.wf_l Z
  obtain ⟨α,g,oa,at',fn,onto,rank⟩ := bound s X hs slice wf
  obtain ⟨p,inc,read⟩ := ko_factor_l Z oa
    (fun y hy t ht => total y (slice.sub_l _ hy) t (slice.sub_l _ ht)) (ko_rank_l Z fn rank) onto label
  obtain ⟨f,hf,keep⟩ := (cap.restrict_l Z size).extend_l Z ot sub un oa at' inc
  exact ⟨f,hf,X,g,slice,wf,rank,label.1.mono_target_l sub,fun y i a yi ya => keep _ _ (read y i a yi ya)⟩

end YesMetaZFC.SetTheory.Descriptive
