import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaReflection

/-! # 保留额外公式的存在见证反射

先在反坍塌图的两端反射一个存在句。见证之间的有界关系可在背景中直接读回。
另有一条任意复杂度的公式，始终在上方传递载体内判断。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c c' π j' t' R S T ν : M.Domain}
variable {C Y Y' κ ξ θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ γ' τ ρ : M.Domain}

variable {a' b' c₀ u' v' w' x' y' z' z v w q' m n : M.Domain}
variable {F' Y₀ B' P' C' A' W₀ V' X₀ K' D₀ B₀ a₀ Z₀ Z₁ : M.Domain}
def Rh_holds_d (W x : M.Domain) (φ : Formula 1 1) : Prop :=
  ∃ (ne : Nonempty {y // M.mem y W}) (ρ : Env (rt_model_l W ne) 1),
    (ρ.bound 0).val = x ∧ Formula.satisfies ρ φ

theoremₛ rh_holds_iff_l {φ : Formula 1 1} (hc : φ.FreeClosed)
    (ne : Nonempty {y // M.mem y W}) (ρ : Env (rt_model_l W ne) 1) :
    Rh_holds_d W (ρ.bound 0).val φ ↔ Formula.satisfies ρ φ := by
  refine ⟨?_,fun h => ⟨ne,ρ,rfl,h⟩⟩
  rintro ⟨_,η,h,ok⟩
  exact (Formula.closed_env_l _ hc (ρ := η) (η := ρ)
    (funext (Fin.cases (Subtype.ext h) (fun i => i.elim0)))).mp ok

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (tn : M.TransitiveSet N) (tw : M.TransitiveSet W)
    (emb : Spred_emb_d I ω N H W H' σ)
include hw tn tw emb

theoremₛ Spred_emb_d.find_l {n} (ψ : Delta0BinarySchema n) (ρ η : Env M n)
    (par : ∀ i, Rd_entry_d (ρ.bound i) (η.bound i) σ)
    {φ : Formula 1 1} (hc : φ.FreeClosed) (yes : Rh_holds_d W a φ)
    (bw : M.mem b W) (check : ψ.denote η a b) :
    ∃ x y, M.mem x N ∧ M.mem y N ∧ ψ.denote ρ x y ∧
      ∃ z, Rd_entry_d x z σ ∧ Rh_holds_d W z φ := by
  have map := (spred_s1_of_emb_l I Z hw emb).bounded_l k tn tw
  obtain_dep ⟨nn,ww⟩ : (∃ x, M.mem x N) ∧ (∃ y, M.mem y W) := by
    obtain_dep ⟨_,_,_,_,src,dst,_⟩ := emb
    exact ⟨src.1.2.1,dst.1.2.1⟩
  obtain_dep ⟨u,un⟩ := nn
  obtain_dep ⟨v,vw⟩ := ww
  have an : M.mem a W := by
    obtain_dep ⟨_,ι,eq,_⟩ := yes
    exact eq ▸ (ι.bound 0).property
  let N₀ := rt_model_l N ⟨⟨u,un⟩⟩
  let W₀ := rt_model_l W ⟨⟨v,vw⟩⟩
  let ξ : Env N₀ n := ⟨fun i => ⟨ρ.bound i,map.inject.1.input_mem_of_pairMember (par i)⟩,fun _ => ⟨u,un⟩⟩
  let ζ : Env W₀ n := ⟨fun i => ⟨η.bound i,map.inject.1.output_mem_of_pairMember (par i)⟩,fun _ => ⟨v,vw⟩⟩
  let e : Fin 1 → Fin (n+1) := fun _ => 0
  let q : Formula 1 n := .existsE (.conj (φ.rename e) (.existsE ψ.code.erase))
  have closed : q.FreeClosed := ⟨(Definitional.Formula.freeClosed_rename _ _).mpr hc,ψ.code.closed⟩
  have law := spred_source_l I Z hw emb _ _ q closed ξ ζ par
  let a' : W₀.Domain := ⟨a,an⟩
  let b' : W₀.Domain := ⟨b,bw⟩
  have abs (U : M.Domain) (tr : M.TransitiveSet U) (ne : Nonempty {z // M.mem z U})
      (ν₀ : Env (rt_model_l U ne) n) (env : Env M n)
      (same : ∀ i, (ν₀.bound i).val = env.bound i) (x y : (rt_model_l U ne).Domain) :
      Formula.satisfies ((ν₀.push x).push y) ψ.code.erase ↔ ψ.denote env x.val y.val := by
    rw [BinarySchema.denote_iff]
    exact (rt_model_delta_l tr ne ψ.delta0 _).trans (Formula.closed_env_l _ ψ.code.closed
      (funext (Fin.cases rfl (Fin.cases rfl same))))
  have upper : Formula.satisfies ζ q := by
    refine (Formula.satisfies_exists_iff ..).mpr ⟨a',(Formula.satisfies_conj_iff ..).mpr
      ⟨?_,(Formula.satisfies_exists_iff ..).mpr ⟨b',?_⟩⟩⟩
    · rw [Formula.satisfies_rename]
      exact (rh_holds_iff_l hc _ ((ζ.push a').reindex e)).mp yes
    · exact (abs W tw _ ζ η (fun _ => rfl) a' b').mpr check
  obtain_dep ⟨x,given⟩ := (Formula.satisfies_exists_iff ..).mp (law.mpr upper)
  obtain ⟨good,more⟩ := (Formula.satisfies_conj_iff ..).mp given
  obtain_dep ⟨y,ok⟩ := (Formula.satisfies_exists_iff ..).mp more
  obtain_dep ⟨z,zw,xz⟩ := map.inject.1.2.2 x.val x.property
  let z' : W₀.Domain := ⟨z,zw⟩
  rw [Formula.satisfies_rename] at good
  exact ⟨x.val,y.val,x.property,y.property,(abs N tn _ ξ ρ (fun _ => rfl) x y).mp ok,z,xz,
    _,(ζ.push z').reindex e,rfl,(spred_source_l I Z hw emb _ _ φ hc ((ξ.push x).reindex e)
      ((ζ.push z').reindex e) (fun _ => xz)).mp good⟩

end YesMetaZFC.SetTheory.InnerModel
