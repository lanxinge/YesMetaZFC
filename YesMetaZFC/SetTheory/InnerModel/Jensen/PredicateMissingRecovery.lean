import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMissingExtract
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateImageUnion

/-! # 由移动极限处的目标表恢复源表
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c S j i x y a b V z h D p α E B Q T U W : M.Domain}
variable {G ζ a' ρ τ G' p' K ζ' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 在移动极限处从所有真低界的初段性质读回源表。
ζ' 是逐点像的上确界，整个推导不需要 ζ' 是 j 的值。 -/
theoremₛ Rth_positive_d.moving_back_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (lx : Ja_value_d B α X) (map : Ra_delta_map_d k X Y j) (num : Rd_entry_d ω ω j)
    (lim : M.IsLimitOrdinal ζ) (wz : M.mem ω ζ) (zx : M.mem ζ X)
    (img : Ra_image_union_d j ζ ζ') (gg : Rd_entry_d G G' j) (tg : M.mem T G')
    (sx : M.mem S X) (trace : Rmf_trace_d ω ζ G j S T)
    (src : Rth_positive_d k ω c X D ρ ζ p W) (tab : Rth_positive_d k ω b Y E τ ζ' p' T)
    (small : ∀ a a', M.mem a ζ → M.MemberSubset ω a → Rd_entry_d a a' j →
      ∃ Q V, Rth_positive_d k ω c X D ρ a p Q ∧ Rth_positive_d k ω b Y E τ a' p' V ∧
        Rst_image_d j Q V) : M.mem W X := by
  have tr := ja_value_trans_l K lx
  have fn := map.inject.1
  haveₛ⟨U,ux,read⟩ := rmf_union_l Z oa lx (fn.input_mem_of_pairMember num) zx
    (fn.input_mem_of_pairMember gg) sx
  have law {a} (az : M.mem a ζ) (wa : M.MemberSubset ω a) (x : M.Domain) :
      Rmf_pick_d ω ζ G S a x ↔ M.mem x W ∧ Rth_scope_d ω a x := by
    haveₛ⟨a',_,aa⟩ := fn.2.2 _ (tr _ zx _ az)
    have sub : M.MemberSubset a' ζ' := fun _ h => (img _).mpr ⟨a,az,a',aa,h⟩
    haveₛ⟨Q,V,lo,hi,front⟩ := small _ _ az wa aa
    have slice y := hi.restrict_l Z hw sub tab (z := y)
    exact (trace.pick_l Z tr map num aa gg tg slice front lim.1 az x).symm.trans
      (lo.restrict_l Z hw (lim.1.transitive _ az) src)
  suffices U = W from this ▸ ux
  refine Z.1.eq_of_same_members U W fun x => (read _).trans ⟨?_,?_⟩
  · rintro ⟨a,az,wa,yes⟩
    exact ((law az wa x).mp yes).1
  intro xw
  haveₛ⟨i,iz,scope⟩ := (src.scope_l Z hw xw).bounded_l Z hw lim
  rcases KP.ordinal_trichotomy_l k (lim.1.mem iz) (hw.isOrdinal k) with rfl | iw | wi
  · exact ⟨_,iz,fun _ h => h,(law iz (fun _ h => h) _).mpr ⟨xw,scope⟩⟩
  · exact ⟨ω,wz,fun _ h => h,(law wz (fun _ h => h) _).mpr
      ⟨xw,scope.mono_l k (hw.transitive k _ iw)⟩⟩
  have wa := (lim.1.mem iz).transitive _ wi
  exact ⟨i,iz,wa,(law iz wa _).mpr ⟨xw,scope⟩⟩

end YesMetaZFC.SetTheory.InnerModel
