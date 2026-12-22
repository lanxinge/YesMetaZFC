import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedSyntax
import YesMetaZFC.Model.SetTheory.Embedding.HereditaryChart

/-! # 可数闭壳中带附加条件的完整初等图反射

第一份结构遗传可数。第二份结构随壳嵌入搬运。附加的二元有界式
同时约束初等图和另一个集合见证，后者可用于同一次反射中的支撑求值。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c c' π j' t' R S T ν : M.Domain}
variable {Y Y' κ ξ θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ γ' τ ρ : M.Domain}
variable {J J' : M.Domain}

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I χ) (wc : M.mem ω χ)
    (hh : H_d I χ W)
    (tn : M.TransitiveSet N) (cl : Rd_closed_d N) (wn : M.mem ω N)
    (closed : ∀ f, Fn0_d ω N f → M.mem f N) (emb : Spred_s1_emb_d I N H W H' σ)
include hw reg wc hh tn cl wn closed emb

theoremₛ Spred_s1_emb_d.reflect_map_l {n} (φ : Delta0BinarySchema n) (ρ η : Env M n)
    (image : ∀ i, Rd_entry_d (ρ.bound i) (η.bound i) σ)
    (tx : M.TransitiveSet X) (size : M.CardinalLessOrEqual I X ω)
    (yy : Rd_entry_d Y Y' σ) (bb : Rd_entry_d B D σ)
    (up : Spred_emb_d I ω X A Y' D j) (gw : M.mem g W) (high : φ.toBinarySchema.denote η j g) :
    ∃ f h, M.mem f N ∧ M.mem h N ∧ Spred_emb_d I ω X A Y B f ∧ φ.toBinarySchema.denote ρ f h := by
  have tw := ZF.h_transitive_l I Z hh
  have map := emb.bounded_l k tn tw
  have ax : M.MemberSubset A X := by
    obtain_dep ⟨_,_,_,_,src,_⟩ := up
    exact src.2.1
  obtain ⟨xx,fixed⟩ := map.fixed_transitive_l Z hw tn cl wn closed tx size
  obtainₛ r,inc := ⟪A ↪ X⟫ using I via ax
  obtain_dep ⟨_,inj⟩ := size
  have aa := map.fixed_countable_l Z hw tn cl wn closed (ZF.exists_compositionInjection Z I inc inj)
    (fun a ha => fixed a (ax a ha))
  obtainₛ P,prod := ⟪ω ×ₖ ω⟫
  obtainₛ L,ops := ⟪ω ×ₖ P⟫
  obtain_dep ⟨E,codes⟩ := scode_exists_l I Z hw
  have ww := map.omega_l k Z hw wn
  obtain ⟨ll,ee⟩ := map.fixed_syntax_l Z hw tn cl wn closed prod ops codes
  obtain_dep ⟨U,uw,ju,gu,cert⟩ := up.h_chart_l C hw reg wc hh L codes
    (map.inject.1.output_mem_of_pairMember ee) (map.inject.1.output_mem_of_pairMember xx)
    (map.inject.1.output_mem_of_pairMember yy) gw
  let env (ξ : Env M n) (y b : M.Domain) := ((((((ξ.push b).push y).push A).push X).push E).push L).push ω
  let e : Fin (n+2) → Fin (n+10) := Fin.cases 0 (Fin.cases 1 (fun i => ⟨i.val+10,by omega⟩))
  let ψ : Delta0UnarySchema (n+7) := {
    code := closedₛ Formula.existsMem .newest (Formula.existsMem (.bound 1) (.conj
      (sft_copy_m (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)
        (.bound 9) (.bound 1) (.bound 2)) (φ.code.erase.rename e)))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (sft_copy_delta_l ..) (φ.delta0.rename_l e))) }
  have res ξ y b u f h : ((((env ξ y b).push u).push f).push h).reindex e = (ξ.push f).push h := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))),rfl⟩
  have sat ξ y b u : ψ.denote (env ξ y b) u ↔
      ∃ f, M.mem f u ∧ ∃ h, M.mem h u ∧ Sft_copy_d k ω L E X A y b f u ∧ φ.toBinarySchema.denote ξ f h := by
    simp only [ψ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_rename,res,sft_copy_sat_l k]
    rfl
  have law := emb.exists_l k tn tw ψ (env ρ Y B) (env η Y' D)
    (Fin.cases ww (Fin.cases ll (Fin.cases ee (Fin.cases xx
      (Fin.cases aa (Fin.cases yy (Fin.cases bb image)))))))
  obtain_dep ⟨T,tn',v⟩ := law.mpr ⟨U,uw,(sat ..).mpr ⟨j,ju,g,gu,cert,high⟩⟩
  obtain_dep ⟨f,ft,h,ht,check,ok⟩ := (sat ..).mp v
  exact ⟨f,h,tn _ tn' _ ft,tn _ tn' _ ht,check.read_l Z hw prod ops codes,ok⟩

end YesMetaZFC.SetTheory.InnerModel
