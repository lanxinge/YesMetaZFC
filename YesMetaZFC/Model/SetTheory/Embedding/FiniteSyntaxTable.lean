import YesMetaZFC.Model.SetTheory.Embedding.PredicateChart

/-! # 检验程序码表确实收齐全部内部公式

用字母表上的有限串包住每个程序。程序有界的自然数见证可在 ω 中寻找。
于是连同码表自身在内，整张初等图的核验只用有界量词。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c c' π j' t' R S T ν : M.Domain}
variable {Y Y' κ ξ θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ γ' τ ρ : M.Domain}
variable {C J J' : M.Domain}

variable (k : M.Models KP) in
set_predicate Sft_codes_d / sft_codes_m (ω L J a) in M using k,k.1 :=
  ⟪∃ n ∈ ω, ∃ F ∈ J, ∃ r ∈ n, ∃ b ∈ ω, kpair0_sat_l(a,F,r) ∧ Fb_program_d(ω,b,n,L,F)⟫

theoremₛ sft_codes_delta_l {m} (ω L J a : Term m) : (sft_codes_m ω L J a).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (fb_program_delta_l ..)))))

variable (k : M.Models KP) in
set_predicate Sft_language_d / sft_language_m (ω P L J E C) in M using k,k.1 :=
  ⟪sh_product_sat_l(P,ω,ω) ∧ sh_product_sat_l(L,ω,P) ∧ Sft_fseq_d(ω,L,J) ∧ sh_product_sat_l(E,J,ω) ∧
    C ⊆ E ∧ ∀ a ∈ E, a ∈ C ↔ Sft_codes_d(ω,L,J,a)⟫

theoremₛ sft_language_delta_l {m} (ω P L J E C : Term m) : (sft_language_m ω P L J E C).IsDelta0 :=
  .conj (sh_product_delta_l ..) (.conj (sh_product_delta_l ..) (.conj (sft_fseq_delta_l ..)
    (.conj (sh_product_delta_l ..) (.conj (.atom ..) (.forallMem _ (.iff (.mem ..) (sft_codes_delta_l ..)))))))

variable (k : M.Models KP) in
set_predicate Sft_map_d / sft_map_m (ω X A Y B j D) in M using k,k.1 :=
  ⟪∃ P ∈ D, ∃ L ∈ D, ∃ J ∈ D, ∃ E ∈ D, ∃ C ∈ D, ∃ T ∈ D,
    Sft_language_d(ω,P,L,J,E,C) ∧ Sft_copy_d(ω,L,C,X,A,Y,B,j,T)⟫

theoremₛ sft_map_delta_l {m} (ω X A Y B j D : Term m) : (sft_map_m ω X A Y B j D).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (sft_language_delta_l ..) (sft_copy_delta_l ..)))))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω)
include hw

theoremₛ sft_language_iff_l (prod : M.IsCartesianProduct I P ω ω) (ops : M.IsCartesianProduct I L ω P)
    (space : Fseq_space_d I ω L J) (pairs : M.IsCartesianProduct I E J ω) :
    Sft_language_d k ω P L J E C ↔ Scode_d I ω C := by
  have equivalence a : M.mem a E ∧ Sft_codes_d k ω L J a ↔ ∃ n F r, Sformula_d I ω a n F r := by
    constructor
    · rintro ⟨_,n,_,F,_,r,rn,b,_,tag,pg⟩
      exact ⟨n,F,r,tag,(pg.read_l Z hw).1,rn⟩
    · rintro ⟨n,F,r,tag,prog,rn⟩
      have fn : M.IsSetFunctionFromTo I F n L := ⟨prog.2.1.2.1,prog.2.1.2.2,fun i hi => by
        obtain_dep ⟨u,iu⟩ := (prog.2.1.2.2 i).mp hi
        exact ⟨u,sfm_node_mem_l I Z hw prod ops (hw.transitive k n prog.1 i hi) (prog.2.2 i u iu),iu⟩⟩
      have fj := (space F).mpr ⟨n,prog.1,fn⟩
      obtain_dep ⟨b,bw,bd⟩ := sbound_exists_l I Z hw prog
      exact ⟨(pairs a).mpr ⟨F,fj,r,hw.transitive k n prog.1 r rn,tag⟩,n,prog.1,F,fj,r,rn,b,bw,tag,
        fb_program_of_l k prog bw bd (fn0_of_function_l k fn)⟩
  constructor
  · rintro ⟨_,_,_,_,sub,read⟩ a
    exact Iff.trans ⟨fun h => ⟨sub _ h,(read a (sub _ h)).mp h⟩,fun ⟨ae,t⟩ => (read a ae).mpr t⟩
      (equivalence a)
  · intro codes
    have yes a := (codes a).trans (equivalence a).symm
    exact ⟨prod,ops,(sft_fseq_iff_l Z hw).mpr space,pairs,fun a h => ((yes a).mp h).1,
      fun a ae => (yes a).trans (and_iff_right ae)⟩

theoremₛ Sft_map_d.read_l (h : Sft_map_d k ω X A Y B j D) : Spred_emb_d I ω X A Y B j := by
  obtain_dep ⟨P,_,L,_,J,_,E,_,C,_,_,_,lang,table⟩ := h
  have space := (sft_fseq_iff_l Z hw).mp lang.2.2.1
  have codes := (sft_language_iff_l Z hw lang.1 lang.2.1 space lang.2.2.2.1).mp lang
  exact table.read_l Z hw lang.1 lang.2.1 codes

end YesMetaZFC.SetTheory.Internal
