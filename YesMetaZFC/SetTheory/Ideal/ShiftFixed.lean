import YesMetaZFC.SetTheory.Ord.GapReindex
import YesMetaZFC.SetTheory.Ideal.ShiftGaps
import YesMetaZFC.SetTheory.Ideal.ClubReindex

/-! # 所有较早的移位共同固定一条闭无界集
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {ω κ : M.Domain}
  (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

def Oc_fixed_d (p : M.Models KP) (κ t : M.Domain) : Prop :=
  ∀ ⦃a b f⦄, Ot_shift_d (kp_pair_l p) κ a b f → M.mem b t →
    ∀ x, M.mem x κ → ¬ M.mem x t → M.PairMember (kp_pair_l p) x x f

theoremₛ oc_fixed_club_l (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal I κ) :
    ∃ L, Oc_club_d κ L ∧ ∀ t, M.mem t L → Oc_fixed_d k κ t := by
  obtainₛ α, step := ⟪succₛ(κ)⟫
  obtain_dep ⟨L, club, tails⟩ := oc_reindex_club_l C hw wk reg step
  refine ⟨L,club,?_⟩
  intro t tl a b f s bt
  have ok := reg.isCardinal.1
  have at' := (ok.mem (club.1.1 t tl)).transitive b bt a s.1
  obtain_dep ⟨u,tail,ku,low⟩ := tails a (ok.transitive b s.2.1 a s.1)
  obtain_dep ⟨v,tail',kv,high⟩ := tails b s.2.1
  obtain_dep ⟨g, shift, edge⟩ := ot_gap_pair_l I Z ok s.1 s.2.1 step tail tail' ku kv
  have eq := shift.unique_l I Z ok s
  subst g
  exact fun x => s.fixed_tail_l I Z (x := x) reg bt (edge t t t (club.1.1 t tl) (low t at' tl) (high t bt tl))

end YesMetaZFC.SetTheory.Ideal
