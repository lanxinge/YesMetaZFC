import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInternalWitnessHull
import YesMetaZFC.SetTheory.Collapse.Uniqueness

/-! # 固定传递种子的见证壳坍塌

在原层 X 内继续下降时，需要区分两种坍塌。较小的结构连同它的谓词
都在 X 里，等高的情形则必须同时认回载体和谓词。以下在原层本身证明
这一性质，并用模型内的公式表达它，以便在层号和内部自然数上取最小元。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}
variable {A' B' C' D' N' T' X' Z₀ J : M.Domain}

set_predicate Rwc_iso_d / rwc_iso_m (H B V C F) in M using (Extensional M) :=
  ⟪Formula.satisfies_isTransitive_iff(V) ∧ Fn0_d(H,V,F) ∧
    (∀ y ∈ V, ∃ x, rd_entry0_sat_l(x,y,F)) ∧
    (∀ a b x y, rd_entry0_sat_l(a,x,F) → rd_entry0_sat_l(b,y,F) → (a ∈ b ↔ x ∈ y)) ∧
    (∀ a b y, rd_entry0_sat_l(a,y,F) → rd_entry0_sat_l(b,y,F) → Formula.satisfies_extensionalEq_iff_eq(a,b)) ∧
    (∀ y, y ∈ C ↔ ∃ x ∈ B, rd_entry0_sat_l(x,y,F))⟫

variable (l : M.Models KP) in
set_predicate Rw_cond_d / rw_cond_m (ω X N Y B c p) in M using l,l.1 :=
  ⟪∀ H, Rw_hull_d(ω,c,Y,H) → N ⊆ H → p ∈ H →
    ∃ V C F, Rwc_iso_d(H,B,V,C,F) ∧
      ((V ∈ X ∧ C ∈ X) ∨ (Formula.satisfies_extensionalEq_iff_eq(V,Y) ∧
        Formula.satisfies_extensionalEq_iff_eq(C,B)))⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ rwc_iso_iff_l :
    Rwc_iso_d H B V C F ↔ M.TransitiveSet V ∧ Mc_iso_d H V F ∧
      ∀ y, M.mem y C ↔ ∃ x, M.mem x B ∧ Rd_entry_d x y F := by
  exact ⟨fun ⟨tv,f,o,m,i,h⟩ => ⟨tv,⟨⟨f,o,m⟩,i⟩,h⟩,
    fun ⟨tv,a,h⟩ => ⟨tv,a.function,a.onto,a.member,a.injective,h⟩⟩

theoremₛ rw_cond_base_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X A R) (tn : M.TransitiveSet N) (nx : M.MemberSubset N X)
    (an : M.mem A N) (p : M.Domain) : Rw_cond_d k ω X N X A c p := by
  intro H h nh ph
  haveₛ⟨d,S,incl⟩ := smdl_substructure_l I Z hs.1 h.1 ⟨p,ph⟩
  have s1 := spred_s1sub_of_witness_l k hs incl (h.witnesses_l Z hw hs (ja_value_trans_l K lx))
  haveₛ⟨V,B,F,_,b,ob,lv,ba,iso,_,_,_,mark⟩ := ra_sigma1_hull_collapse_l via []
  have tv := ja_value_trans_l K lv
  have fix x (xn : M.mem x N) y (xy : Rd_entry_d x y F) : x = y :=
    mc_fixed_transitive_l K tn nh xn (iso.toMc_map_d.canonical_l K tv xy)
  have eq : B = A := by
    refine Z.1.eq_of_same_members B A fun y => (mark y).trans ⟨?_,?_⟩
    · rintro ⟨x,xa,xy⟩
      exact fix x (tn A an x xa) y xy ▸ xa
    · intro ya
      haveₛ⟨x,_,yx⟩ := iso.function.2.1 y (nh _ (tn A an y ya))
      exact ⟨y,ya,(fix y (tn A an y ya) x yx).symm ▸ yx⟩
  subst B
  refine ⟨V,A,F,rwc_iso_iff_l.mpr ⟨tv,iso,mark⟩,?_⟩
  rcases KP.ordinal_trichotomy_l k ob oa with eq | lt | gt
  · exact .inr ⟨ja_value_unique_l K (eq ▸ lv) lx,rfl⟩
  · exact .inl ⟨ja_value_mem_l K lt lv lx,nx A an⟩
  · exact (KP.mem_irrefl_d k α (ba _ gt)).elim

theoremₛ Rw_hull_d.collapse_l (hw) (ty : M.TransitiveSet Y)
    (hs : Spred_d I c Y B R) (h : Rw_hull_d k ω c Y H) (ph : M.mem p H) :
    ∃ V C F j d S, M.TransitiveSet V ∧ Mc_iso_d H V F ∧ M.IsSetBijectionFromTo I j V H ∧
      (∀ x y, Rd_entry_d y x j ↔ Rd_entry_d x y F) ∧
      (∀ y, M.mem y C ↔ ∃ x, M.mem x B ∧ Rd_entry_d x y F) ∧
      ∃ src : Spred_d I d V C S, Spred_s1map_d I d S c R j src.1 hs.1 := by
  haveₛ⟨e,T,incl⟩ := smdl_substructure_l I Z hs.1 h.1 ⟨p,ph⟩
  have s1 := spred_s1sub_of_witness_l k hs incl (h.witnesses_l Z hw hs ty)
  haveₛ⟨V,C,F,j,tv,iso,emb,bij,inv,mark⟩ := spred_s1sub_collapse_l via []
  haveₛ⟨d,S,c',R',src,dst,f⟩ := emb
  obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 hs dst
  exact ⟨V,C,F,j,d,S,tv,iso,bij,inv,mark,src,f⟩

theoremₛ Rw_cond_d.collapse_l (hw) (ty : M.TransitiveSet Y)
    (hs : Spred_d I c Y B R) (cond : Rw_cond_d k ω X N Y B c p)
    (h : Rw_hull_d k ω c Y H) (nh : M.MemberSubset N H) (ph : M.mem p H) :
    ∃ V C F j d S, M.TransitiveSet V ∧ Mc_iso_d H V F ∧ M.IsSetBijectionFromTo I j V H ∧
      (∀ x y, Rd_entry_d y x j ↔ Rd_entry_d x y F) ∧
      (∀ y, M.mem y C ↔ ∃ x, M.mem x B ∧ Rd_entry_d x y F) ∧
      ((M.mem V X ∧ M.mem C X) ∨ (V = Y ∧ C = B)) ∧
      ∃ src : Spred_d I d V C S, Spred_s1map_d I d S c R j src.1 hs.1 := by
  haveₛ⟨V,C,F,j,d,S,tv,iso,bij,inv,mark,src,f⟩ := h.collapse_l Z hw ty hs ph
  haveₛ⟨V',C',G,image,alt⟩ := cond H h nh ph
  obtain ⟨tv',iso',mark'⟩ := rwc_iso_iff_l.mp image
  obtain ⟨rfl,rfl⟩ := mc_map_unique_l K iso.toMc_map_d iso'.toMc_map_d tv tv'
  obtain rfl := Z.1.eq_of_same_members C C' fun z => (mark z).trans (mark' z).symm
  exact ⟨V,C,F,j,d,S,tv,iso,bij,inv,mark,alt,src,f⟩

end YesMetaZFC.SetTheory.InnerModel
