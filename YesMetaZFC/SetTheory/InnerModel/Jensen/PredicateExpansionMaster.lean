import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateExpansionTables

/-! # 真值图的起始行与旧列回读

第一张真值图由统一的主码真值式产生。后续扩张只须再读出已有的一列，
故无需在扩张后的结构上重新解释最初的内部语法。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}
variable {A' B' C' D' N' T' X' Z₀ J : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hs : Spred_d I c Y B R)
local_alias "N₀" => smdl_structure_l I (R := R) hs.1.2.1
include hs

/-- 列可以来自较高的结构。只需在当前层能读出编码谓词的限制。 -/
theoremₛ Rnm_tagged_d.sigma_l (ty : M.TransitiveSet Y) (cy : Rd_closed_d Y)
    (yx : M.MemberSubset Y X) (read : Rwc_s1_d hs E) {j} (col : Rnm_tagged_d j X P E) : Rwc_s1_d hs P := by
  have rules := rp_closed_l hs
  have tag : Rp_form_d hs (l := 3) (fun v => Num_d j (v 1) ∧ KPair_d M (v 0) (v 1) (v 2)) :=
    rp_delta_l Z hs ty (set! (w i v) ⟪⌜num0_m j⌝ₚ(i) ∧ ⌜kpair0_m⌝ₚ(w,i,v)⟫)
      (.conj (num0_delta_l ..) (kpair0_delta_l ..)) (by closedₛ) (fun _ =>
        (Formula.satisfies_conj_iff ..).trans (and_congr (num0_sat_l Z.1 j ..) (kpair0_sat_l Z.1 ..)))
  have source : Rp_form_d hs (l := 1) (fun v => M.mem (v 0) E) := read
  have test := rules.conj (rules.rename source (fun _ => (0 : Fin 3))) tag
  change Rp_form_d hs (l := 1) (fun v => M.mem (v 0) P)
  refine rules.congr (rules.ex (rules.ex test)) fun v inside => ?_
  have vx := yx _ (inside 0)
  constructor
  · rintro ⟨i,iy,w,wy,we,num,code⟩
    exact (col _ vx _ (yx _ wy) ⟨i,yx _ iy,num,code⟩).mp we
  · intro h
    haveₛ⟨w,wy,i,iy,num,code⟩ := cy.tag_l k j (inside 0)
    exact ⟨i,iy,w,wy,(col _ vx _ (yx _ wy) ⟨i,yx _ iy,num,code⟩).mpr h,num,code⟩

theoremₛ Rwc_marker_d.sigma_l (ty : M.TransitiveSet Y) (cy : Rd_closed_d Y)
    (yx : M.MemberSubset Y X) (read : Rwc_s1_d hs E) (mark : Rwc_marker_d X A E) : Rwc_s1_d hs A := by
  rcases mark with rfl | zero | three
  · exact read
  · exact Rnm_tagged_d.sigma_l Z hs ty cy yx read (j := 0) zero
  exact Rnm_tagged_d.sigma_l Z hs ty cy yx read (j := 3) three

variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (ly : Ja_value_d A β Y) (cl : Ra_closed_d B Y)
include hw ob ly cl

theoremₛ Rth_plot_d.master_l (zero : Num_d 0 i) (plot : Rth_plot_d k ω c Y θ i P) :
    Rwc_s1_d hs P := by
  have ty := ja_value_trans_l K ly
  obtain ⟨φ,hφ,cφ,uniform⟩ := ra_mc_formula_l Z hw
  have test := uniform ob ly hs cl
  let arg : Fin 3 → Term 4 := fun i => .bound (([0,2,1] : List (Fin 4)).get i)
  let key : Formula 1 4 := set! (z y x p) ⟪⌜rd_triple0_m⌝ₚ(p, x, y, z)⟫
  have dk : key.IsDelta0 := rd_triple0_delta_l ..
  have ck : key.FreeClosed := by closedₛ [key]
  obtain ⟨ψ,hψ,cψ,read⟩ := pr_s1_guard_l (.pure dk) (pr_base_closed_l _ ck) (hφ.bind_l arg)
    ((Definitional.Formula.freeClosed_bind_iff_of_closed arg (fun _ => rfl) φ).mpr cφ)
  refine ⟨_,.existsE (.existsE (.existsE hψ)),cψ,fun η => ?_⟩
  have row (a p z : N₀.Domain) :
      Formula.satisfies (((η.push a).push p).push z) ψ ↔
        Rd_triple_d (η.bound 0).val a.val p.val z.val ∧ Ra_mc_row_d k ω c Y a.val p.val z.val := by
    let ξ := ((η.push a).push p).push z
    exact (read ξ).trans (and_congr
      ((pr_base_sat_l I k hs ty ξ key dk).trans (rd_triple0_sat_l Z.1 _ (.bound 3) (.bound 2) (.bound 1) .newest))
      ((Formula.satisfies_bind_closed_l ⟨φ,cφ⟩ ξ .newest arg).trans (test _)))
  simp only [Formula.satisfies_exists_iff,row]
  refine Iff.trans ?_ (plot _).symm
  constructor
  · rintro ⟨a,p,z,code,yes⟩
    haveₛ⟨T,t⟩ := ra_mc_exists_l Z (c := c) (C := Y) (ρ := a.val) (p := p.val) hw
    exact ⟨(η.bound 0).property,a.val,p.val,z.val,code,T,.inl ⟨zero,t⟩,(t z.val).mpr yes⟩
  · rintro ⟨wy,a,p,z,tag,T,tab,zt⟩
    obtain ⟨v,pz,av⟩ := tag
    obtain ⟨ay,vy⟩ := av.mem_l M ty wy
    obtain ⟨py,zy⟩ := pz.mem_l M ty vy
    rcases tab with ⟨_,t⟩ | ⟨m,mi,_⟩
    · exact ⟨⟨a,ay⟩,⟨p,py⟩,⟨z,zy⟩,⟨v,pz,av⟩,(t z).mp zt⟩
    · exact (zero m mi).elim

end YesMetaZFC.SetTheory.InnerModel
