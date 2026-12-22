import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaTrace
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalTruth
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSupportSections

/-! # 以旧层中的对象命名高层的元素

零号名字直接返回旧对象。一号名字含内部程序、更新槽及赋值，返回
有真值证书的解。暂时允许同一名字有多个值，待取理论截面后再判定唯一性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}

variable (l : M.Models KP) in
set_predicate Rnm_value_d / rnm_value_m (X B p w y) in M using l,l.1 :=
  ⟪ra_tag_sat_l[0] (X,w,y) ∨
    ∃ q ∈ X, ra_tag_sat_l[1] (X,w,q) ∧
    ∃ a ∈ X, ∃ i ∈ X, ∃ s ∈ X, rd_triple0_sat_l(q,a,i,s) ∧
    ∃ U ∈ X, ∃ D ∈ X, ∃ R ∈ X, ∃ W ∈ X, Ra_cut_d(B,U,D) ∧
      Ra_swc_d(y,U,D,R,W,p,a,i,s)⟫

variable (l : M.Models KP) in
set_predicate Rnm_name_d / rnm_name_m (X B p w y) in M using l,l.1 :=
  ⟪Rnm_value_d(X,B,p,w,y) ∧
    ∀ z ∈ X, Rnm_value_d(X,B,p,w,z) → Formula.satisfies_extensionalEq_iff_eq(z,y)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Ra_tag_d.literal_l (l : M.Models KP) (h : Ra_tag_d 0 X w y) :
    Rnm_name_d l X B p w y := by
  refine ⟨.inl h,?_⟩
  rintro z _ (tag | ⟨q,_,tag,_⟩)
  · exact (tag.unique_l l h).2
  · cases (h.unique_l l tag).1

theoremₛ Rnm_name_d.unique_l {l : M.Models KP} (zy : M.mem z X)
    (h : Rnm_name_d l X B p w y) (g : Rnm_name_d l X B p w z) : z = y :=
  h.2 z zy g.1

variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include hw oa lx hs cl

theoremₛ Rnm_value_d.program_l (px : M.mem p X) (yx : M.mem y X)
    (ha : Ss1_formula_d I ω a n F r) (iw : M.mem i ω) (sx : M.mem s X)
    (tag : Ra_tag_d 1 X w q) (code : Rd_triple_d q a i s) (qx : M.mem q X) :
    Rnm_value_d k X B p w y ↔ Ssk_wit_d I ω c X p a i s y := by
  have ax := ja_sformula_mem_l Z hw oa lx px ha.1
  have ix := ja_nat_subset_l Z hw lx px i iw
  rw [ja_s1_witness_cert_l Z hw oa lx hs cl ha ax px iw yx]
  constructor
  · rintro (zero | ⟨q',_,one,a',_,i',_,s',_,triple,U,ux,D,dx,S,tx,W,wx,cut,ok⟩)
    · cases (zero.unique_l k tag).1
    obtain rfl := (tag.unique_l k one).2
    obtain ⟨rfl,rfl,rfl⟩ := code.unique_l triple
    exact ⟨⟨U,ux⟩,⟨D,dx⟩,⟨S,tx⟩,⟨W,wx⟩,cut,ok⟩
  · rintro ⟨U,D,S,W,cut,ok⟩
    exact .inr ⟨q,qx,tag,a,ax,i,ix,s,sx,code,U.val,U.property,D.val,D.property,S.val,S.property,
      W.val,W.property,cut,ok⟩

/-- 有界参数域上的一次单值 Σ₁ 定义可以缩成该域所在层中的名字。 -/
theoremₛ rnm_program_name_l (cu : Rd_closed_d U) (wu : M.MemberSubset ω U)
    (vu : M.MemberSubset V U) (ux : M.MemberSubset U X) (px : M.mem p X) (yx : M.mem y X)
    (ha : Ss1_formula_d I ω a n F r) (iw : M.mem i ω) (mw : M.mem m ω)
    (fn : M.IsSetFunctionFromTo I s m V)
    (yes : ∀ z, M.mem z X → (Ssk_wit_d I ω c X p a i s z ↔ z = y)) :
    ∃ w, M.mem w U ∧ Rnm_name_d k X B p w y := by
  have au := rd_sformula_mem_l Z hw cu wu ha.1
  have iu := wu i iw
  have su := rd_finite_seq_mem_l Z hw cu iu mw (fn.mono_target_l I vu)
  obtain_dep ⟨q,code⟩ := pc_triple_exists_l k a i s
  have qu := cu .triple a i s au iu su q (rd_triple_value_l Z.1 code)
  obtain_dep ⟨w,wu',t,tu,num,pair⟩ := cu.tag_l k 1 qu
  have tag : Ra_tag_d 1 X w q := ⟨t,ux _ tu,num,pair⟩
  have same z (zx : M.mem z X) :=
    (Rnm_value_d.program_l Z hw oa lx hs cl px zx ha iw (ux _ su) tag code (ux _ qu)).trans (yes z zx)
  exact ⟨w,wu',(same y yx).mpr rfl,fun z zx => (same z zx).mp⟩

/-- 低序数有限实参连同内部程序都在旧层内，不必把高层的参数 p 放入名字。 -/
theoremₛ Ra_r1_gen_d.names_l (cu : Rd_closed_d U) (wu : M.MemberSubset ω U)
    (vu : M.MemberSubset ν U) (ux : M.MemberSubset U X)
    (px : M.mem p X) (gen : Ra_r1_gen_d k ω c X ν p) (yx : M.mem y X) :
    ∃ w, M.mem w U ∧ Rnm_name_d k X B p w y := by
  obtain_dep ⟨a,n,F,r,i,m,s,ha,iw,mw,fn,yes⟩ := gen y yx
  exact rnm_program_name_l Z hw oa lx hs cl cu wu vu ux px yx ha iw mw fn yes

end YesMetaZFC.SetTheory.InnerModel
