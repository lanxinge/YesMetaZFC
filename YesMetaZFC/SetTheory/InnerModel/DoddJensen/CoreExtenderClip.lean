import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderCone

/-! # 在一个坐标上有界就能截短整条下降链

逐步将命中界传给下一项。逐项的截短函数属于 K，选择这些函数的
可数序列只需属于背景模型。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ θ δ X Y j A G T F α β γ f g ξ η R S B P o : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
include hw

variable (a : Extensional M) in
private set_predicate Dj_clip_row_d / dj_clip_row_m (κ β F i g) in M using a :=
  ⟪∃ f, rd_entry0_sat_l(i,f,F) ∧ ∀ l ∈ κ, ∀ y ∈ β,
    rd_entry0_sat_l(l,y,f) → rd_entry0_sat_l(l,y,g)⟫

namespace Dj_long_chain_d
variable (r : Dj_frame_d k κ X δ Y j) (chain : Dj_long_chain_d k ω κ j δ α F T)
  (zero : ∀ x, ¬ M.mem x o) (of' : Rd_entry_d o f F) (ox : Rd_entry_d o ξ T)
  (ob : M.IsOrdinal β) (bound : Dj_term_bound_d j ξ f β)
include r chain zero of' ox ob bound

theoremₛ clip_l (ok : M.IsOrdinal κ) : Dj_long_desc_d k ω κ j δ β := by
  obtain_dep ⟨tn,⟨L,fn⟩,rows,step⟩ := chain
  have all n (nw : M.mem n ω) : ∀ u x, Rd_entry_d n u F → Rd_entry_d n x T → Dj_term_bound_d j x u β := by
    apply hw.induction (fun n => ∀ u x, Rd_entry_d n u F → Rd_entry_d n x T → Dj_term_bound_d j x u β)
      ?_ ?_ ?_ n nw
    · obtainₛ D, read := ⟪i ∈ ω | ∀ u x, rd_entry0_sat_l(i,u,F) → rd_entry0_sat_l(i,x,T) →
        Dj_term_bound_d(j,x,u,β)⟫
      exact ⟨D,read⟩
    · intro a empty u x au ax
      obtain rfl := Z.1.eq_of_same_members a o (fun y => iff_of_false (empty y) (zero y))
      exact (fn0_function_l k fn).1.2 _ _ _ of' au ▸ (fn0_function_l k tn).1.2 _ _ _ ox ax ▸ bound
    · intro i iw ih l li v y lv ly
      obtain_dep ⟨u,_,iu⟩ := fn.2.1 i iw
      obtain_dep ⟨x,_,ix⟩ := tn.2.1 i iw
      exact (step i l u v x y li iu lv ix ly).down_l Z r (tn.bound_l ix).2 (tn.bound_l ly).2
        (rows i u iu).2 (ih u x iu ix) ob.transitive
  have ne : ∃ d, M.mem d β := by
    obtain_dep ⟨i,h⟩ := r.witness_l Z (P := fun i => ∃ y, M.mem y β ∧ Rd_entry_d i y f) bound
    exact h.imp fun _ t => t.1
  obtain_dep ⟨d,db⟩ := ne
  have ck := dj_core_ordinal_l Z (ω := ω) κ ok
  have cb := dj_core_ordinal_l Z (ω := ω) β ob
  obtain_dep ⟨G,_,sp⟩ := dj_function_space_l Z hw ck cb
  let φ : BinarySchema 3 := ⟨closedₛ dj_clip_row_m (.bound 2) (.bound 3)
    (.bound 4) (.bound 1) .newest⟩
  let ρ : Env M 3 := ⟨Fin.cases κ (Fin.cases β (fun _ => F)),fun _ => F⟩
  have read i g : φ.denote ρ i g ↔ Dj_clip_row_d κ β F i g := readₛ dj_clip_row_sat_l Z.1 ..
  obtain_dep ⟨W,wn,pick⟩ := ZFC.uniformize_formula_l I C φ ρ (X := ω) (Y := G) (by
    intro i iw
    obtain_dep ⟨u,_,iu⟩ := fn.2.1 i iw
    obtain ⟨cu,fu⟩ := rows i u iu
    obtain_dep ⟨g,cg,gn,same⟩ := dj_clip_l Z hw ck cb db cu fu
    exact ⟨g,(sp g).mpr ⟨cg,gn⟩,(read i g).mpr ⟨u,iu,fun l _ y yb ly => same l y yb ly⟩⟩)
  refine ⟨W,T,tn,⟨G,fn0_of_function_l k wn⟩,fun i v iv => (sp v).mp
    (wn.output_mem_of_pairMember iv),?_⟩
  intro i l u v x y li iu lv ix ly
  obtain_dep ⟨a,ia,left⟩ := (read i u).mp (pick i u iu)
  obtain_dep ⟨b,lb,right⟩ := (read l v).mp (pick l v lv)
  obtain_dep ⟨R,S,rs,yx,lt⟩ := (step i l a b x y li ia lb ix ly).cut_l Z r
    (tn.bound_l ix).2 (tn.bound_l ly).2 (rows i a ia).2 (all i (fn.bound_l ia).1 a x ia ix)
  refine ⟨R,S,rs,yx,fun t tk q qk tq => ?_⟩
  obtain_dep ⟨w,z,tw,qz,wz,zb⟩ := lt t tk q qk tq
  exact ⟨w,z,right t tk w (ob.transitive z zb w wz) tw,left q qk z zb qz,wz⟩

end Dj_long_chain_d

end YesMetaZFC.SetTheory.InnerModel
