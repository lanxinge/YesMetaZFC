import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHighHull
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaCondensation

/-! # 相对 Jensen 层的传递共尾像

即使谓词本身不是层内元素，所有层内迹的像仍能拼成一个目标谓词。
任意有限多个目标元素都在同一个传递像界中，故只需在该界搬运一步闭包。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A B X Y a j i : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

structure Ra_delta_map_d (l : M.Models KP) (X Y j : M.Domain) : Prop where
  inject : M.IsSetInjectionFromTo (kp_pair_l l) j X Y
  delta : ∀ {n} {φ : Formula 1 n}, φ.IsDelta0 → φ.FreeClosed → ∀ ρ σ : Env M n,
    (∀ i, Rd_entry_d (ρ.bound i) (σ.bound i) j) → (Formula.satisfies ρ φ ↔ Formula.satisfies σ φ)

private set_predicate Ra_pairs_d / ra_pairs_m (A i) in M :=
  ⟪∀ p ∈ A, ∃ x ∈ i, ∃ y ∈ i, kpair0_sat_l(p,x,y)⟫

private theoremₛ ra_pairs_delta_l {n} (A i : Term n) : (ra_pairs_m A i).IsDelta0 :=
  .forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))

namespace Ra_delta_map_d
variable (f : Ra_delta_map_d k X Y j) (ab : Rd_entry_d A B j)
include f ab

/-- 支撑逐点不动的二元关系作为集合也不动。 -/
theoremₛ fixed_relation_l (ii : Rd_entry_d i i j)
    (fix : ∀ x, M.mem x i → Rd_entry_d x x j) (rel : M.IsSetRelationOn I A i) : B = A := by
  have src : Ra_pairs_d A i := by
    intro p pa
    obtain_dep ⟨x,y,tag⟩ := rel.1 p pa
    have ⟨xi,yi⟩ := rel.2 x y ⟨p,tag,pa⟩
    exact ⟨x,xi,y,yi,tag⟩
  have dst : Ra_pairs_d B i := by
    transferₛ from src via f.delta using [ab,ii,ra_pairs_delta_l]
  have same p (pair : ∃ x, M.mem x i ∧ ∃ y, M.mem y i ∧ KPair_d M p x y) :
      M.mem p A ↔ M.mem p B := by
    obtain_dep ⟨x,xi,y,yi,xy⟩ := pair
    have read D : M.mem p D ↔ Rd_entry_d x y D :=
      ⟨fun h => ⟨p,xy,h⟩,fun ⟨q,tag,h⟩ => I.unique tag xy ▸ h⟩
    rw [read,read]
    transferₛ via f.delta using [fix x xi,fix y yi,ab,rd_entry0_delta_l] reading rd_entry0_sat_l
  exact Z.1.eq_of_same_members B A fun p =>
    ⟨fun h => (same p (dst p h)).mpr h,fun h => (same p (src p h)).mp h⟩

omit ab in
/-- 给定源谓词，取所有层内谓词片段之像的并。每张迹的像都是新谓词的精确迹。 -/
theoremₛ trace_l (ty : M.TransitiveSet Y) (A : M.Domain) : ∃ B, M.MemberSubset B Y ∧ Ra_fin_map_d k X A Y B j := by
  obtainₛ B,read := ⟪y ∈ Y | ∃ P Q, P ⊆ A ∧ rd_entry0_sat_l(P,Q,j) ∧ y ∈ Q⟫
  have sub y hy := ((read y).mp hy).1
  refine ⟨B,sub,f.inject,?_,?_,?_,?_⟩
  · intro a b u v au bv
    transferₛ via f.delta using [au,bv] reading Formula.satisfies_mem_iff
  · intro a u au tr
    transferₛ from tr via f.delta using [au] reading Formula.satisfies_isTransitive_iff
  · intro a b u v au bv cut
    have ba : M.MemberSubset b a := fun x hx => (cut.1 x hx).1
    have vu : M.MemberSubset v u := by
      transferₛ from ba via f.delta using [bv,au] reading Formula.satisfies_subset_iff
    refine ⟨fun x xv => ⟨vu x xv,(read x).mpr ⟨?_,b,v,fun t h => (cut.1 t h).2,bv,xv⟩⟩,?_⟩
    · exact ty v (f.inject.1.output_mem_of_pairMember bv) x xv
    · intro x xu xb
      obtain_dep ⟨_,P,Q,pa,pq,xq⟩ := (read x).mp xb
      let φ : Formula 1 3 := Formula.forallMem .newest
        (.imp (.mem .newest (.bound 2)) (.mem .newest (.bound 3)))
      let ρ (P a b : M.Domain) : Env M 3 := ⟨Fin.cases P (Fin.cases a (fun _ => b)),fun _ => a⟩
      have sat P a b : Formula.satisfies (ρ P a b) φ ↔ ∀ t, M.mem t P → M.mem t a → M.mem t b := by
        simp only [φ,Formula.satisfies_forallMem_iff,Formula.satisfies_imp_iff,Formula.satisfies_mem_iff]
        rfl
      have law := f.delta (φ := φ) (.forallMem _ (.imp (.mem ..) (.mem ..)))
        (by simp -implicitDefEqProofs [φ,Definitional.Formula.FreeClosed]) (ρ P a b) (ρ Q u v) (Fin.cases pq (Fin.cases au (fun _ => bv)))
      exact (sat Q u v).mp (law.mp ((sat P a b).mpr fun t tp ta => cut.2 t ta (pa t tp))) x xq xu
  · intro r a b c d u v w z au bv cw dz val
    transferₛ from val via f.delta using [au,bv,cw,dz,k,rd_graph_delta_l,rd_graph_closed_l] reading rd_graph_sat_l

variable (oa : M.IsOrdinal a) (lx : Ja_value_d A a X) (ty : M.TransitiveSet Y) (co : Ra_cofinal_d Y j)
include oa lx ty co
omit ab in
theoremₛ closed_l {H} (cl₀ : Ra_closed_d H X) (fin : Ra_fin_map_d k X H Y B j) : Ra_closed_d B Y := by
  have cl : Rd_closed_d Y := by
    intro op x y z hx hy hz t val
    obtain_dep ⟨U,V,uv,tu,_,all⟩ := fin.cover_l Z ⟨a,oa,lx⟩ co [x,y,z] (by
      intro w hw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl | rfl | rfl <;> assumption) ⟨x,hx⟩
    obtain_dep ⟨D,step⟩ := rd_step_exists_l k U
    have dx := rd_step_closed_l k (ja_value_closed_l K oa lx).1 (f.inject.1.input_mem_of_pairMember uv) tu step
    obtain_dep ⟨E,ey,de⟩ := f.inject.1.2.2 D dx
    have out : Rd_step_d V E := by
      transferₛ from step via f.delta using [uv,de,k,rd_step_delta_l] reading rd_step_sat_l
    exact ty E ey t ((out t).mpr (.inr ⟨op,x,y,z,all x (by simp),all y (by simp),all z (by simp),val⟩))
  refine ⟨cl,?_⟩
  intro x hx y cut
  obtain_dep ⟨U,V,uv,_,tv,xv⟩ := fin.cover_l Z ⟨a,oa,lx⟩ co [x] (by simpa using hx) ⟨x,hx⟩
  obtain_dep ⟨P,trace⟩ := ra_cut_exists_l k H U
  have px := cl₀.2 U (f.inject.1.input_mem_of_pairMember uv) P trace
  obtain_dep ⟨Q,qy,pq⟩ := f.inject.1.2.2 P px
  have target := fin.cut uv pq trace
  have sub := tv x (xv x (by simp))
  exact (cl.with_pred_l k qy).2 x hx y
    ⟨fun t ht => ⟨(cut.1 t ht).1,target.2 t (sub t (cut.1 t ht).1) (cut.1 t ht).2⟩,
      fun t tx tq => cut.2 t tx (target.1 t tq).2⟩

omit ab in
/-- 同时识别目标层和谓词。无界见证只需原图在成员意义下共尾。 -/
theoremₛ active_l (hw : M.IsOmega ω) (ne : ∃ x, M.mem x X) (sub : M.MemberSubset A X) :
    ∃ B, M.MemberSubset B Y ∧ Ra_level_d B Y ∧ Spred_s1_emb_d I X A Y B j ∧ Ra_fin_map_d k X A Y B j := by
  obtain_dep ⟨B,by',fin⟩ := f.trace_l Z ty A
  obtain_dep ⟨c,R,sx⟩ := spred_exists_l I Z ne sub
  obtain_dep ⟨x,hx⟩ := ne
  obtain_dep ⟨y,hy,_⟩ := f.inject.1.2.2 x hx
  obtain_dep ⟨d,S,sy⟩ := spred_exists_l I Z ⟨y,hy⟩ by'
  have emb : Spred_s1_emb_d I X A Y B j :=
    ⟨c,R,d,S,sx,sy,fin.sigma1_l Z ⟨a,oa,lx⟩ (ja_value_closed_l K oa lx) ty co sx sy⟩
  exact ⟨B,by',spred_cofinal_level_l I Z hw oa lx ty (f.closed_l Z oa lx ty co (ja_value_closed_l K oa lx) fin) emb co,emb,fin⟩

/-- 谓词是源层元素时，拼出的迹就是整个谓词的像。 -/
theoremₛ level_l (hw : M.IsOmega ω) : Ra_level_d B Y ∧ Spred_s1_emb_d I X A Y B j := by
  have ax := f.inject.1.input_mem_of_pairMember ab
  have sub := ja_value_trans_l K lx A ax
  obtain_dep ⟨P,py,lev,emb,fin⟩ := f.active_l Z oa lx ty co hw ⟨A,ax⟩ sub
  have cut := fin.cut ab ab ⟨fun x h => ⟨h,h⟩,fun _ h _ => h⟩
  have eq : P = B := by
    apply Z.1.eq_of_same_members
    intro y
    refine ⟨fun yp => ?_,fun yb => (cut.1 y yb).2⟩
    obtain_dep ⟨C,D,cd,yd⟩ := co y (py y yp)
    obtain_dep ⟨E,ce⟩ := ra_cut_exists_l k A C
    have ex := (ja_value_closed_l K oa lx).2 C (f.inject.1.input_mem_of_pairMember cd) E ce
    obtain_dep ⟨F,_,ef⟩ := f.inject.1.2.2 E ex
    have ea : M.MemberSubset E A := fun x xe => (ce.1 x xe).2
    have fb : M.MemberSubset F B := by
      transferₛ from ea via f.delta using [ef,ab] reading Formula.satisfies_subset_iff
    exact fb _ ((fin.cut cd ef ce).2 y yd yp)
  exact eq ▸ And.intro lev emb

end Ra_delta_map_d
end YesMetaZFC.SetTheory.InnerModel
