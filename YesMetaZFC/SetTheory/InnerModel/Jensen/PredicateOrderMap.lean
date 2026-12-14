import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrderSegment
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaComposition
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaRange

/-! # 有界初等图保持局部良序及最小见证
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {X A α L a Y B β P b c R d S j : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

namespace Spred_s0map_d
variable (oa : M.IsOrdinal a) (lx : Ja_value_d A a X) (ob : M.IsOrdinal b) (ly : Ja_value_d B b Y)
  (op : M.IsOrdinal α) (ol : Ra_order_value_d A α X L)
  (oq : M.IsOrdinal β) (or' : Ra_order_value_d B β Y P)
  (sx : Spred_d I c X A R) (sy : Spred_d I d Y B S)
  (f : Spred_s0map_d I c R d S j sx.1 sy.1)
include oa lx ob ly op ol oq or' f

/-- 给定一个点，取含它的规范微层。微层及其次序的像仍是目标全序的初段。 -/
theoremₛ order_segment_l {x} (xx : M.mem x X) :
    ∃ T D U E, M.mem x T ∧ Rw_end_d T D X L ∧ Rw_end_d U E Y P ∧
      Rd_entry_d T U j ∧ Rd_entry_d D E j := by
  obtain_dep ⟨u, T, tx, D, ou, lt, xt⟩ := ja_order_cover_l Z oa lx xx
  obtain_dep ⟨_, p, _, _, cert⟩ := (ja_order_seg_cert_l Z oa lx tx (fun _ _ => Iff.rfl)).mpr ⟨u, ou, lt⟩
  have dx := (cert.2.2.1.mem_l M (ja_value_trans_l K lx) p.property).2
  obtain_dep ⟨U, uy, tu⟩ := f.inject.1.2.2 T tx
  obtain_dep ⟨E, ey, de⟩ := f.inject.1.2.2 D dx
  let ρ : Env (smdl_structure_l I (R := R) sx.1.2.1) 2 :=
    ⟨Fin.cases ⟨T, tx⟩ (fun _ => ⟨D, dx⟩), fun _ => ⟨T, tx⟩⟩
  let η : Env (smdl_structure_l I (R := S) sy.1.2.1) 2 :=
    ⟨Fin.cases ⟨U, uy⟩ (fun _ => ⟨E, ey⟩), fun _ => ⟨U, uy⟩⟩
  have sat := (pr_order_seg_read_l Z oa lx sx (fun _ _ => Iff.rfl) ρ).mpr ⟨u, ou, lt⟩
  have out := f.sigma1_forward_l I pr_order_seg_sigma1_l pr_order_seg_closed_l ρ η
    (Fin.cases tu (fun _ => de)) sat
  obtain_dep ⟨v, ov, lu⟩ := (pr_order_seg_read_l Z ob ly sy (fun _ _ => Iff.rfl) η).mp out
  exact ⟨T, D, U, E, xt, ra_order_inside_l K ou op lt ol tx, ra_order_inside_l K ov oq lu or' uy, tu, de⟩

theoremₛ order_l {x y x' y'} (xx : Rd_entry_d x x' j) (yy : Rd_entry_d y y' j) :
    Rd_entry_d x y L ↔ Rd_entry_d x' y' P := by
  obtain_dep ⟨_, _, _, _, yt, i, i', tu, de⟩ :=
    f.order_segment_l Z oa lx ob ly op ol oq or' sx sy (f.inject.1.input_mem_of_pairMember yy)
  rw [i.2 x y yt, i'.2 x' y' ((f.mem_l k sx sy yy tu).mp yt)]
  exact and_congr (f.mem_l k sx sy xx tu)
    (f.entry_l k sx sy (ja_value_trans_l K lx) (ja_value_trans_l K ly) xx yy de)

/-- 有界公式的最小解仍为像参数下的最小解。只检验一个有序微层，
无需在原层中把整个良序当成集合。 -/
theoremₛ minimum_l {n} (φ : Delta0UnarySchema n) (ρ η : Env M n)
    (par : ∀ i, Rd_entry_d (ρ.bound i) (η.bound i) j) {x y} (xy : Rd_entry_d x y j)
    (val : φ.denote ρ x) (min : ∀ t, M.mem t X → Rd_entry_d t x L → ¬ φ.denote ρ t) :
    φ.denote η y ∧ ∀ t, M.mem t Y → Rd_entry_d t y P → ¬ φ.denote η t := by
  have tx := ja_value_trans_l K lx
  have ty := ja_value_trans_l K ly
  have abs := f.base_l I k sx sy tx ty φ.delta0 φ.code.closed (ρ.push x) (η.push y) (Fin.cases xy par)
  refine ⟨(UnarySchema.denote_iff _ _ _).mpr (abs.mp ((UnarySchema.denote_iff _ _ _).mp val)), ?_⟩
  obtain_dep ⟨T, D, U, E, xt, i, i', tu, de⟩ := f.order_segment_l Z oa lx ob ly op ol oq or' sx sy
    (f.inject.1.input_mem_of_pairMember xy)
  obtain_dep ⟨H, hx, test⟩ := ja_separation_l Z oa lx (f.inject.1.input_mem_of_pairMember tu) φ ρ
    (fun t => f.inject.1.input_mem_of_pairMember (par t))
  obtain_dep ⟨G, _, hg⟩ := f.inject.1.2.2 H hx
  have out := (delta_separates_l I (f.base_l I k sx sy tx ty) φ ρ η par hg tu).mp test
  let ψ : Formula 1 3 := Formula.forallMem .newest (.neg (rd_entry0_m .newest (.bound 2) (.bound 3)))
  let ξ (a b c : M.Domain) : Env M 3 := ⟨Fin.cases a (Fin.cases b (fun _ => c)), fun _ => a⟩
  have read a b c : Formula.satisfies (ξ a b c) ψ ↔ ∀ t, M.mem t a → ¬ Rd_entry_d t b c := by
    simp only [ψ, Formula.satisfies_forallMem_iff, Formula.satisfies_neg_iff, rd_entry0_sat_l Z.1]
    rfl
  have map := f.base_l I k sx sy tx ty (p := ψ) (.forallMem _ (.neg (rd_entry0_delta_l ..)))
    (by simp -implicitDefEqProofs [ψ, Definitional.Formula.FreeClosed]) (ξ H x D) (ξ G y E)
    (Fin.cases hg (Fin.cases xy (fun _ => de)))
  have no t (th : M.mem t H) (lt : Rd_entry_d t x D) : False := by
    have v := (test t).mp th
    exact min t (i.1 t v.1) ((i.2 t x xt).mpr ⟨v.1, lt⟩) v.2
  intro t _ lt val'
  have row := (i'.2 t y ((f.mem_l k sx sy xy tu).mp xt)).mp lt
  exact (read G y E).mp (map.mp ((read H x D).mpr no)) t ((out t).mpr ⟨row.1, val'⟩) row.2

end Spred_s0map_d

end YesMetaZFC.SetTheory.InnerModel
