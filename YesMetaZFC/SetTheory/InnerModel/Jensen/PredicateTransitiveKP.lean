import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemTransitive
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFinite
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Finite
import YesMetaZFC.Model.SetTheory.LevyReflection.SmallModel
import YesMetaZFC.SetTheory.Card.FiniteImage

/-! # 传递 KP 载体内外的有限参数和 Skolem 闭性

程序长度、指令表及标记集都在载体内。这里的有限性相对于背景模型的 ω，
无需它的自然数是外部标准的。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {B : M.Domain} (tr : M.TransitiveSet B)
  (ne : Nonempty {x // M.mem x B})
local_alias "N" => rt_model_l B ne
variable (l : N.Models KP)
include l tr

theorem rt_rd_closed_l (k : M.Models KP) : Rd_closed_d B := by
  intro f a b c ha hb hc d val
  obtain_dep ⟨v, hv⟩ := rd_fun_exists_l l f ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
  let ρ : Env N 4 := ⟨fun i => [v, ⟨c, hc⟩, ⟨b, hb⟩, ⟨a, ha⟩].get i, fun _ => v⟩
  have h := (rt_model_delta_l tr ne (rd_graph_delta_l f (.bound 3) (.bound 2) (.bound 1) .newest) ρ).mp
    ((rd_graph_sat_l l ρ f _ _ _ _).mpr hv)
  have w : Rd_fun_d f a b c v.val := (rd_graph_sat_l k _ _ _ _ _ _).mp h
  exact rd_fun_unique_l k.1 w val ▸ v.property

variable (Z : M.Models ZF) {w : N.Domain} (hw : M.IsOmega w.val)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "J" => kp_pair_l l
include Z hw

theorem rt_finite_set_l {a : N.Domain} (fin : Finite_d I w.val a.val) : Finite_d J w a := by
  obtain_dep ⟨n, nw, f, hf⟩ := fin
  let m : N.Domain := ⟨n, tr w.val w.property n nw⟩
  obtain_dep ⟨P, prod⟩ := KP.kprod_exists_l k a.val n
  have nf : Finite_d I w.val n := ⟨n, nw, ZF.exists_inclusionInjection Z I (fun _ h => h)⟩
  have fp : M.MemberSubset f P := by
    intro z zf
    obtain_dep ⟨x, y, pair⟩ := hf.1.1.1 z zf
    have xy : Rd_entry_d x y f := ⟨z, pair, zf⟩
    exact (prod z).mpr ⟨x, hf.1.input_mem_of_pairMember xy, y, hf.1.output_mem_of_pairMember xy, pair⟩
  have cl := rt_rd_closed_l tr ne l k
  have pb : M.MemberSubset P B := by
    intro z zp
    obtain_dep ⟨x, xa, y, yn, pair⟩ := (prod z).mp zp
    exact cl .opair x y n (tr a.val a.property x xa) (tr n m.property y yn) m.property z
      (rd_opair_value_l Z.1 pair)
  have ff := ZF.finite_subset_l I Z (ZF.finite_product_l I Z hw ⟨n, nw, f, hf⟩ nf prod) fp
  let g : N.Domain := ⟨f, rd_finite_mem_l Z hw cl a.property ff fun z hz => pb z (fp z hz)⟩
  refine ⟨m, nw, g, fn0_function_l l ((rt_fn_l tr ne Z.1 a m g).mpr (fn0_of_function_l k hf.1)), ?_⟩
  exact fun x y z xz yz => Subtype.ext (hf.2 x.val y.val z.val
    ((rt_entry_l tr ne Z.1 x z g).mp xz) ((rt_entry_l tr ne Z.1 y z g).mp yz))

/-- 每份背景内部的 Σ₁ 程序都能在传递载体中逐字读出。 -/
theorem rt_ss1_l {a n F r : M.Domain} (pg : Ss1_formula_d I w.val a n F r) :
    ∃ v m G t : N.Domain, Ss1_formula_d J w v m G t ∧ v.val = a ∧ m.val = n ∧ G.val = F ∧ t.val = r := by
  let e : N.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := rt_model_full_l tr ne
  have wo := rt_omega_l tr ne Z.1 w hw
  have cl := rt_rd_closed_l tr ne l k
  obtain_dep ⟨⟨code, sf, rn⟩, T, U, lab, ru⟩ := pg
  let m : N.Domain := ⟨n, tr w.val w.property n sf.1⟩
  let t : N.Domain := ⟨r, tr n m.property r rn⟩
  obtain_dep ⟨P, prod⟩ := KP.kprod_exists_l l w w
  obtain_dep ⟨Q, letters⟩ := KP.kprod_exists_l l w P
  have prod' := image_product_l (hEM := l.1) (hPM := KP.exists_pair l)
    (hEN := Z.1) (hPN := KP.exists_pair k) e ei full prod
  have letters' := image_product_l (hEM := l.1) (hPM := KP.exists_pair l)
    (hEN := Z.1) (hPN := KP.exists_pair k) e ei full letters
  have fn := sfm_letter_function_l k hw sf prod' letters'
  let G : N.Domain := ⟨F, rd_finite_seq_mem_l Z hw cl w.property sf.1
    (fn.mono_target_l I (tr Q.val Q.property))⟩
  have g : Sfm_d J w m G := (image_sfm_kp_l e ei full l k wo hw).mpr sf
  have nf : Finite_d I w.val n := ⟨n, sf.1, ZF.exists_inclusionInjection Z I (fun _ h => h)⟩
  have inside {D} (s : M.MemberSubset D n) : M.mem D B :=
    rd_finite_mem_l Z hw cl w.property (ZF.finite_subset_l I Z nf s)
      (fun x hx => tr n m.property x (s x hx))
  let X : N.Domain := ⟨T, inside lab.1.1⟩
  let Y : N.Domain := ⟨U, inside lab.2.1⟩
  obtain_dep ⟨v, pair⟩ := J.total G t
  exact ⟨v, m, G, t, ⟨⟨pair, g, rn⟩, X, Y, (ss1_roots_image_l l k e ei full g).mpr lab, ru⟩,
    kpair_unique_l M Z.1 (image_kpair_l e full pair) code, rfl, rfl, rfl⟩

theorem rt_sw_closed_l {A C L H : N.Domain} (h : Ra_sw_closed_d l w A C L H) :
    Ra_sw_closed_d k w.val A.val C.val L.val H.val := by
  have sub := KP.kp_sub_image_l Subtype.val (rt_model_full_l tr ne) h.1
  refine ⟨sub, ?_⟩
  intro u uh a n F r pg i iw b bw s fs x xc val
  obtain_dep ⟨v, m, G, t, p, rfl, rfl, rfl, rfl⟩ := rt_ss1_l tr ne l Z hw pg
  let y : N.Domain := ⟨x, tr C.val C.property x xc⟩
  let z : N.Domain := ⟨u, tr H.val H.property u uh⟩
  let j : N.Domain := ⟨i, tr w.val w.property i iw⟩
  let d : N.Domain := ⟨b, tr w.val w.property b bw⟩
  let f : N.Domain := ⟨s, rd_finite_seq_mem_l Z hw (rt_rd_closed_l tr ne l k) w.property bw
    (fs.mono_target_l I (tr H.val H.property))⟩
  exact h.2 z uh v m G t p j iw d bw f
    (fn0_function_l l ((rt_fn_l tr ne Z.1 d H f).mpr (fn0_of_function_l k fs))) y xc
    ((Ra_sw_val_d.image_iff_l l k Subtype.val (fun _ _ eq => Subtype.ext eq) (rt_model_full_l tr ne)).mpr val)

end YesMetaZFC.SetTheory.InnerModel
