import YesMetaZFC.SetTheory.Stationary.CountableSharpGoodClubWire
import YesMetaZFC.Model.Forcing.Order.QueryContext
import YesMetaZFC.Model.Forcing.Ground.RealGround

/-! # 初始树根在同一好壳泛型中判定实际实码 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u

/-- 根参数依次为保留名字、自然数、比较高度和查询值。负侧是同一实码判定的否定。 -/
noncomputable def cr_tree_root_m (s : Bool) : Formula 1 4 :=
  let φ : Formula 1 4 := cr_real_query_m (.bound 1) (.bound 2) (.bound 3)
  if s then φ else .neg φ

theorem cr_tree_root_closed_l (s : Bool) : (cr_tree_root_m s).FreeClosed := by
  cases s <;> simp -implicitDefEqProofs [cr_tree_root_m,Definitional.Formula.FreeClosed]

theorem cr_tree_root_sat_l {M : Structure.{u}} (Z : M.Models ZF) (s : Bool) (ρ : Env M 4) :
    Formula.satisfies ρ (cr_tree_root_m s) ↔
      if s then Cr_real_query_d Z (ρ.bound 1) (ρ.bound 2) (ρ.bound 3)
      else ¬ Cr_real_query_d Z (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) := by
  cases s <;> simp only [cr_tree_root_m,Bool.false_eq_true,ite_false,ite_true,
    Formula.satisfies_neg_iff,cr_real_query_sat_l Z] <;> rfl

variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 根所接受的原查询名字在实际壳商中的像正是分支的第一坐标。
    因此同一个实码在两侧分别给出地面 sharp 的成员性和非成员性。 -/
theorem cr_good_shell_root_l {ω χ α₀ X D Y B F κ V c R A α x : M.Domain}
    (hw : M.IsOmega ω) (ba : Baire_d I ω A) (sharp : Cr_sharp_club_d Z ω A α D)
    (good : ¬ Cr_bad_shell_d I ω χ α₀ X D Y)
    (elem : Bh_elem_d I ω X Y) (count : M.CardinalLessOrEqual I Y ω)
    (wy : M.mem ω Y) (χy : M.mem χ Y) (ay : M.mem α₀ Y)
    (tr : M.TransitiveSet B) (iso : Mc_iso_d Y B F) (acc : Acc M.mem B)
    (src : Smem_d I c B R) (rank : V_d I κ V) (kk : Rd_entry_d χ κ F)
    (real : Fn0_d ω ω x) :
    let N := smdl_structure_l I (R := R) src.1.2.1
    ∀ (ZN : N.Models ZF) (w a q t r τ b p : N.Domain) {H : M.Domain},
      w.val = ω → Rd_entry_d ω w.val F → Rd_entry_d α₀ a.val F →
      M.mem q.val V → M.mem t.val V →
      ∀ (_O : Cond_order_d N q t q), Gset_d q.val t.val q.val B H →
        M.mem b.val H → M.mem p.val H → Name_d N q r →
        Fn_value_d ZN Subtype.val q t q w τ (fun v => M.mem v.val H) x →
        ∀ s, Qs_force_d (cr_tree_root_m s) q t r w a τ b p →
          if s then ∃ y, Rc_read_d I ω x y ∧ M.mem y D
          else ¬ ∃ y, Rc_read_d I ω x y ∧ M.mem y D := by
  dsimp only
  intro ZN w a q t r τ b p H wω ww aa qV tV O coded hb hp nr named s force
  obtain_dep ⟨ZL,j,w',a',ji,jf,jg,gw,ga,truth⟩ :=
    cr_good_shell_extension_l CM hw ba sharp good elem count wy χy ay tr iso acc src rank kk
      ZN w a q t wω ww aa qV tV O coded
  have g := ((src.generic_code_l I Z.1 tr (ZF.modelsKP ZN) q t q H).mp coded).2
  obtain_dep ⟨k,y,τy,ground,fn,read⟩ := named
  obtain_dep ⟨k₀,checks,kf,_⟩ := check_map_l O ZN g hb
  have eq : k₀ = k := funext fun u => (gval_check_map_l O ZN g hb k₀ checks u (k u)).mp (ground u)
  subst k₀
  have ew := (ground w).unique_l O ZN g gw
  have ea := (ground a).unique_l O ZN g ga
  have value := read.image_eq_l (ZF.modelsKP Z) (ZF.modelsKP ZL) j ji jf (smem_full_l I src tr)
    (fun u => jg u _ (ground u)) fn (fn0_function_l (ZF.modelsKP Z) real).1.1
  obtain_dep ⟨z,rz⟩ := name_value_l (R := t) (z := q) (U := fun v => M.mem v.val H) nr
  have sat := (qs_truth_l ZN O g (cr_tree_root_closed_l s) (ω := w) (a := a) hb k ground rz τy).mp
    ⟨p,hp,force⟩
  have read := (cr_tree_root_sat_l ZL s ⟨fun i => [z,k w,k a,y].get i,fun _ => z⟩).mp sat
  change (if s then Cr_real_query_d ZL (k w) (k a) y else ¬ Cr_real_query_d ZL (k w) (k a) y) at read
  rw [ew,ea] at read
  have cmp := truth y
  rw [value] at cmp
  cases s
  · exact fun h => read (cmp.mpr h)
  · exact cmp.mp read

end YesMetaZFC.SetTheory.Stationary
