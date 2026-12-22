import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateImageUnion

/-! # 传递谓词结构中有界见证的回拉

外部使用同一条集合论公式。参数沿实际初等图取像，存在量词的见证
留在各自的传递载体里，不假定它属于参数像的并。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (k : M.Models KP) {X A Y B j : M.Domain}
local_alias "I" => kp_pair_l k

variable (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (f : Spred_s1_emb_d I X A Y B j)
include tx ty f

theoremₛ Spred_s1_emb_d.bounded_l : Ra_delta_map_d k X Y j := by
  obtain_dep ⟨_,_,_,_,sx,sy,map⟩ := f
  exact ⟨map.inject,fun {_ _} d c => map.s0_l.base_l I k sx sy tx ty d c⟩

theoremₛ Spred_s1_emb_d.exists_l {n} (φ : Delta0UnarySchema n) (ρ η : Env M n)
    (image : ∀ i, Rd_entry_d (ρ.bound i) (η.bound i) j) :
    (∃ x, M.mem x X ∧ φ.denote ρ x) ↔ ∃ y, M.mem y Y ∧ φ.denote η y := by
  obtain_dep ⟨c,R,d,S,sx,sy,map⟩ := f
  obtain_dep ⟨a,ax⟩ := sx.1.2.1
  obtain_dep ⟨b,by'⟩ := sy.1.2.1
  let u : Env (smdl_structure_l I (R := R) sx.1.2.1) n :=
    ⟨fun i => ⟨ρ.bound i,map.inject.1.input_mem_of_pairMember (image i)⟩,fun _ => ⟨a,ax⟩⟩
  let v : Env (smdl_structure_l I (R := S) sy.1.2.1) n :=
    ⟨fun i => ⟨η.bound i,map.inject.1.output_mem_of_pairMember (image i)⟩,fun _ => ⟨b,by'⟩⟩
  have law := map.source (.existsE (pr_base_m φ.code.erase)) (pr_base_closed_l _ φ.code.closed)
    (.existsE (.bounded (.pure φ.delta0))) u v image
  rw [pr_exists_base_l I k sx tx u φ,pr_exists_base_l I k sy ty v φ] at law
  have cg (τ σ : Env M n) (eq : τ.bound = σ.bound) (x) : φ.denote τ x ↔ φ.denote σ x := by
    rw [UnarySchema.denote_iff,UnarySchema.denote_iff]
    exact Formula.closed_env_l _ φ.code.closed (ρ := τ.push x) (η := σ.push x)
      (funext (Fin.cases rfl (fun i => congrFun eq i)))
  exact (exists_congr fun x => and_congr Iff.rfl
    (cg ρ (pr_env_l I (hs := sx) u) rfl x)).trans
    (law.trans (exists_congr fun x => and_congr Iff.rfl (cg _ η rfl x)))

omit tx ty f in
theoremₛ Ra_delta_map_d.omega_l (Z : M.Models ZF) {ω} (hw : M.IsOmega ω)
    (map : Ra_delta_map_d k X Y j) (wx : M.mem ω X) : Rd_entry_d ω ω j := by
  obtain_dep ⟨v,_,wv⟩ := map.inject.1.2.2 ω wx
  have fixed : Omega0_d v ↔ v = ω := omega0_iff_l (ZF.models_kpi_l Z) hw
  have hv : Omega0_d v := by
    transferₛ from ((omega0_iff_l (ZF.models_kpi_l Z) hw).mpr rfl) via map.delta
      using [wv,omega0_delta_l] reading omega0_sat_l
  exact fixed.mp hv ▸ wv

end YesMetaZFC.SetTheory.InnerModel
