import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformLanguage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformPrevious

/-! # 带编号的关系与其逐点读法
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X c R j f i y n z t h D p u v w B Q U κ K : M.Domain}
variable {l : M.Domain}

/-- 通过可变编号 f 询问原关系。 -/
def Rk_number_d (X : M.Domain) (Φ : M.Domain → M.Domain → Prop) (i h : M.Domain) : Prop :=
  ∃ f, M.mem f X ∧ ∃ y, M.mem y X ∧ ∃ w, M.mem w X ∧
    (KPair_d M h f y ∧ Rd_entry_d w i f) ∧ Φ w y

/-- 默认参数首项 u 与一列 t 在许可的序数界上给出同一个编号查询。 -/
def Rk_index_d (X D u t : M.Domain) (bound : M.Domain → Prop)
    (Φ : M.Domain → M.Domain → Prop) : Prop :=
  ∀ {f y h p U κ Q}, M.mem f X → M.mem y X → KPair_d M h f y → KPair_d M p u h →
    bound κ → M.MemberSubset κ X → Co_inj0_d U κ f → Rth_at_d D κ p Q →
      ∀ z i, Rd_entry_d z i f → (Rd_entry_d i t Q ↔ Φ z y)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {Φ : M.Domain → M.Domain → Prop} (tr : M.TransitiveSet X)
include Z tr

theoremₛ Rdf_pure_d.number_l {hs : Spred_d I c X B R}
    {L : {n : Nat} → ((Fin n → M.Domain) → Prop) → Prop}
    (rules : Rdf_pure_d hs L) (test : L (n := 2) (fun v => Φ (v 0) (v 1))) :
    L (n := 2) (fun v => Rk_number_d X Φ (v 0) (v 1)) := by
  have tag : Rp_form_d hs (l := 5) (fun v =>
      KPair_d M (v 4) (v 2) (v 1) ∧ Rd_entry_d (v 0) (v 3) (v 2)) :=
    rp_delta_l Z hs tr (set! (w y f i h) ⟪⌜kpair0_m⌝ₚ(h,f,y) ∧ ⌜rd_entry0_m⌝ₚ(w,i,f)⟫)
      (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..)) (by closedₛ)
      (fun _ => (Formula.satisfies_conj_iff ..).trans (and_congr (kpair0_sat_l Z.1 ..) (rd_entry0_sat_l Z.1 ..)))
  exact rules.ex (rules.ex (rules.ex (rules.conj (rules.lift tag)
    (rules.rename test (fun j => j.castSucc.castSucc.castSucc)))))

theoremₛ rk_number_iff_l (fx : M.mem f X) (yx : M.mem y X) (fy : KPair_d M h f y)
    (inj : Co_inj0_d U κ f) (wi : Rd_entry_d w i f) :
    Rk_number_d X Φ i h ↔ Φ w y := by
  have wx := (rd_entry_transitive_l tr fx wi).1
  refine ⟨?_,fun h => ⟨f,fx,y,yx,w,wx,⟨fy,wi⟩,h⟩⟩
  rintro ⟨_,_,_,_,_,_,⟨tag,wi'⟩,yes⟩
  obtain ⟨rfl,rfl⟩ := I.injective fy tag
  exact ((co_inj0_iff_l k).mp inj).2 _ _ _ wi' wi ▸ yes

end YesMetaZFC.SetTheory.InnerModel
