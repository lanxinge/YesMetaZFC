import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTermDefinition
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrderMap

/-! # 从局部有序微层读出全层的规范序 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {A α γ X L c R x y : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

/-- 比较 x 与 y，只需取一个包含 y 的有序微层；所有严格前驱都在其中。 -/
theoremₛ ja_order_read_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ X L) (yx : M.mem y X) :
    Rd_entry_d x y L ↔ ∃ T, M.mem T X ∧ ∃ D, M.mem D X ∧
      (∃ u, M.IsOrdinal u ∧ Ra_order_value_d A u T D) ∧ M.mem y T ∧ M.mem x T ∧ Rd_entry_d x y D := by
  constructor
  · intro xy
    obtain_dep ⟨u,T,tx,D,ou,lt,yt⟩ := ja_order_cover_l Z oa lx yx
    obtain_dep ⟨_,p,_,_,cert⟩ := (ja_order_seg_cert_l Z oa lx tx (fun _ _ => Iff.rfl)).mpr ⟨u,ou,lt⟩
    have dx := (cert.2.2.1.mem_l M (ja_value_trans_l K lx) p.property).2
    exact ⟨T,tx,D,dx,⟨u,ou,lt⟩,yt,((ra_order_inside_l K ou og lt ord tx).2 x y yt).mp xy⟩
  · rintro ⟨T,tx,D,_,⟨u,ou,lt⟩,yt,xy⟩
    exact ((ra_order_inside_l K ou og lt ord tx).2 x y yt).mpr xy

theoremₛ ra_idf_entry_l {b : Idf_base_m I} (tr : M.TransitiveSet b.X) (hs : Spred_d I c b.X A b.R)
    {d} (i j f : Fin d) : b.defines (fun v => Rd_entry_d (v i) (v j) (v f)) :=
  ra_idf_delta_l Z tr hs (rd_entry0_m (.bound i) (.bound j) (.bound f))
    (by simp -implicitDefEqProofs) (rd_entry0_delta_l ..)
    (fun ρ => rd_entry0_sat_l Z.1 ρ (.bound i) (.bound j) (.bound f))

theoremₛ ra_idf_order_l {b : Idf_base_m I} (oa : M.IsOrdinal α) (lx : Ja_value_d A α b.X)
    (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ b.X L) (hs : Spred_d I c b.X A b.R) :
    b.test (fun x y => Rd_entry_d x y L) := by
  have tr := ja_value_trans_l K lx
  have seg : b.test (fun T D => ∃ u, M.IsOrdinal u ∧ Ra_order_value_d A u T D) :=
    ra_idf_template_l Z hs pr_order_seg_m pr_order_seg_closed_l
      (pr_order_seg_read_l Z oa lx hs (fun _ _ => Iff.rfl))
  have inside := ra_idf_mem_l Z (b := b) tr hs (3 : Fin 4) 1
  have left := ra_idf_mem_l Z (b := b) tr hs (2 : Fin 4) 1
  have edge := ra_idf_entry_l Z (b := b) tr hs (2 : Fin 4) 3 0
  have body := (seg.use_l 1 0).and_l Z (inside.and_l Z (left.and_l Z edge))
  exact ((body.ex_l Z).ex_l Z).congr_l fun _ h => (ja_order_read_l Z oa lx og ord (h 1)).symm

end YesMetaZFC.SetTheory.InnerModel
