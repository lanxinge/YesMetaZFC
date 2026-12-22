import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateEvaluationImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCountableImage
import YesMetaZFC.Model.SetTheory.Embedding.FiniteArrowCheck

/-! # 可数闭壳固定完整的内部公式码

字母表由自然数的有序对组成。公式的程序是有限长字母串，
因此在模型内逐项核对即可，同时包括外部未必标准的程序。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c c' π j' t' R S T ν : M.Domain}
variable {Y Y' κ ξ θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ γ' τ ρ : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable {C n m : M.Domain}
variable (hw : M.IsOmega ω) (tn : M.TransitiveSet N) (cl : Rd_closed_d N)
    (wn : M.mem ω N) (map : Ra_delta_map_d k N W σ)
    (closed : ∀ f, Fn0_d ω N f → M.mem f N)
include hw tn cl wn map closed

omit hw tn wn closed in
theoremₛ Ra_delta_map_d.fixed_pair_l (xx : Rd_entry_d x x σ) (yy : Rd_entry_d y y σ)
    (tag : KPair_d M p x y) : Rd_entry_d p p σ := by
  have xn := map.inject.1.input_mem_of_pairMember xx
  have yn := map.inject.1.input_mem_of_pairMember yy
  have pn := cl .opair x y x xn yn xn p (rd_opair_value_l Z.1 tag)
  obtain_dep ⟨q,_,pq⟩ := map.inject.1.2.2 p pn
  have pair : KPair_d M q x y := by
    transferₛ from tag via map.delta using [pq,xx,yy,kpair0_delta_l] reading kpair0_sat_l
  exact I.unique pair tag ▸ pq

theoremₛ Ra_delta_map_d.fixed_syntax_l (prod : M.IsCartesianProduct I P ω ω)
    (ops : M.IsCartesianProduct I L ω P) (codes : Scode_d I ω C) :
    Rd_entry_d L L σ ∧ Rd_entry_d C C σ := by
  have nat i (iw : M.mem i ω) := map.natural_l Z hw tn iw (tn _ wn _ iw)
  have op x (xl : M.mem x L) : Rd_entry_d x x σ := by
    obtain_dep ⟨i,iw,p,pp,ip⟩ := (ops x).mp xl
    obtain_dep ⟨a,aw,b,bw,ab⟩ := (prod p).mp pp
    exact map.fixed_pair_l Z cl (nat i iw) (map.fixed_pair_l Z cl (nat a aw) (nat b bw) ab) ip
  obtainₛ j,hj := ⟪idₛ(ω)⟫ using I
  have size : M.CardinalLessOrEqual I ω ω := ⟨j,hj.1⟩
  have small := ZF.countable_product_l I Z hw size (ZF.countable_product_l I Z hw size size prod) ops
  have ll := map.fixed_countable_l Z hw tn cl wn closed small op
  refine ⟨ll,map.fixed_countable_l Z hw tn cl wn closed (scode_countable_l I Z hw codes) ?_⟩
  intro a ac
  obtain_dep ⟨n,F,r,tag,prog,rn⟩ := (codes a).mp ac
  have fl : M.IsSetFunctionFromTo I F n L := ⟨prog.2.1.2.1,prog.2.1.2.2,fun i hi => by
    obtain_dep ⟨v,iv⟩ := (prog.2.1.2.2 i).mp hi
    exact ⟨v,sfm_node_mem_l I Z hw prod ops (hw.transitive k n prog.1 i hi) (prog.2.2 i v iv),iv⟩⟩
  exact map.fixed_pair_l Z cl (map.fixed_tuple_l Z hw tn cl wn op prog.1 (fn0_of_function_l k fl))
    (nat r (hw.transitive k n prog.1 r rn)) tag

end YesMetaZFC.SetTheory.InnerModel
