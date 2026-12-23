import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportRefinement
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeChoice
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaValues

/-! # 正次数可定义函数的支撑名字
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R d f g P x a b A V n t h H D F q p u : M.Domain}
variable {α m E B L s U W G ρ : M.Domain}

/-- 先收集源上相应次数的全部可定义子集。支撑名字再从中取
有限幂上的全函数图，允许图本身在源层外。 -/
def Eu_pool_d (l : M.Models KP) (ω c X P : M.Domain) (kind : Ru_kind M) : Prop :=
  ∀ f, M.mem f P ↔ Ru_graph_d l ω c X kind f

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

include Z in
theoremₛ eu_pool_l (ω c X : M.Domain) (kind : Ru_kind M) : ∃ P, Eu_pool_d k ω c X P kind := by
  letₛ U := ⟪𝒫(X)⟫
  cases kind with
  | one =>
    obtainₛ P,read := ⟪f ∈ U | Ra_s1_subset_d(ω,c,X,X,f)⟫ using I
    refine ⟨P,fun f => (read _).trans (and_iff_right_of_imp ?_)⟩
    rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,spec⟩
    exact (hU f).mpr fun p pf => ((spec p).mp pf).1
  | step _ _ D σ =>
    obtainₛ P,read := ⟪f ∈ U | Rg_set_d(ω,c,X,D,σ,f)⟫ using I
    refine ⟨P,fun f => (read _).trans (and_iff_right_of_imp ?_)⟩
    rintro ⟨_,_,_,_,_,_,_,_,_,spec⟩
    exact (hU f).mpr fun p pf => ((spec p).mp pf).1

/-- 扩大代表类，原名字间的整张隶属关系保持不变。 -/
theoremₛ Ew_raw_d.inclusion_l (xp : M.MemberSubset A P)
    (low : Ew_raw_d ω d L A X F G V) (high : Ew_raw_d ω d L P X F H W) :
    M.MemberSubset G H ∧ ∀ p q, M.mem p G → M.mem q G →
      (Rd_entry_d p q V ↔ Rd_entry_d p q W) := by
  have sub : M.MemberSubset G H := by
    intro u ug
    haveₛ⟨n,a,f,tag,nw,inj,fx,fn⟩ := (low.node _).mp ug
    exact (high.node _).mpr ⟨n,a,f,tag,nw,inj,xp _ fx,fn⟩
  refine ⟨sub,fun p q pg qg => ?_⟩
  simp only [low.edge,high.edge,pg,qg,sub p pg,sub q qg,true_and]

variable {kind : Ru_kind M}
variable (hw : M.IsOmega ω) (hs : Spred_d I c X B R)
    (pool : Eu_pool_d k ω c X P kind) (ready : Ru_ready_d k ω c X d kind)
include Z hw hs pool ready

variable (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d A α X)
    (amen : Ra_closed_d B X) (dx : M.mem d X)
include oa lx amen dx

/-- 在源内只构造有限坐标投影。将它代入原来的函数图，即得到共同支撑上的图。 -/
theoremₛ Eu_pool_d.represent_l (node : Eg_word_d ω P d L X p)
    (nw : M.mem n ω) (inj : Co_inj0_d n L a) (cover : Ew_covers_d p a) :
    ∃ g, Ew_rep_d d L P X p n a g := by
  haveₛ⟨m,b,f,tag,mw,key,fp,fun'⟩ := node
  haveₛ⟨h,fh,hb⟩ := (cover m b f tag).map_l Z key.1 inj
  have src := ja_generated_source_l Z hw oa lx dx
  have wx := src.closed.naturals_l Z hw dx
  have hx := rd_finite_seq_mem_l Z hw src.closed dx mw (fn0_function_l k
    (fh.mono_target_l (src.transitive _ (wx n nw))))
  haveₛ⟨D,dd,sp⟩ := src.space _ mw
  haveₛ⟨E,ex,sq⟩ := src.space _ nw
  let φ : Delta0BinarySchema 4 := {
    code := closedₛ set! (s t m n d h) ⟪⌜cp0_m⌝ₚ(m,n,d,h,s,t)⟫
    delta0 := deltaₛ cp0_delta_l .. }
  let ρ := envₛ[m,n,d,h]
  have test s t : φ.toBinarySchema.denote ρ t s ↔ Cp0_d m n d h s t := readₛ cp0_sat_l Z.1 ..
  haveₛ⟨u,ux,fu,pick⟩ := ja_uniform_l Z oa lx ex dd φ ρ (by rowₛ [wx m mw,wx n nw]) (by
    intro s se
    haveₛ⟨t,ct⟩ := cp0_exists_l k fh ((sq s).mp se)
    exact ⟨t,(sp _).mpr ct.1,(test s t).mpr ct⟩)
  have ff := fun'.at_l Z.1 sp
  haveₛ⟨g,comp,def'⟩ := ready.comp_l Z hw oa lx hs amen
    (src.transitive _ ex) (src.transitive _ dd) fu ff ux ((pool _).mp fp)
  refine ⟨g,(pool _).mpr def',⟨E,sq,comp.1⟩,fun e fe s sa x sx => ?_⟩
  haveₛ⟨t,_,st⟩ := fu.2.1 _ ((sq _).mpr sa.1)
  exact (Ew_value_d.read_l tag).mpr ⟨t,Cp0_d.assoc_l inj.1 fh hb fe sa
    ((test _ _).mp (pick _ _ st)),(comp.value_l fu ff st).mp sx⟩

end YesMetaZFC.SetTheory.LargeCardinal
