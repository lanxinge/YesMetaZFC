import YesMetaZFC.SetTheory.Stationary.SingleTowerTrace
open scoped YesMetaZFC.Tactic.Slim

/-! # 由地面序数函数回到塔商中的函数

坍塌所用的商图和递归图都是扩张内的集合。先在扩张内从这两张图选择代表，
归一化后用完备性把代表定义域固定下来，最后在原始塔商内以同一种子求值。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (zC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l zC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))
variable {ω δ V P R : M.Domain} {G : M.Domain → Prop} (hw : M.IsOmega ω)
  (woodin : Woodin_d I δ) (rank : V_d I δ V)
  (carrier : Ct_carrier_d I ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d a b)
  (generic : Generic_d M P R P G)
local_alias "N" => ft_structure_l (ZFC.models_zf_l zC) order generic
local_alias "E" => extension_l M (ZFC.models_zf_l zC) P R P G
variable (e : M.Domain → (E).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (E).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ground : ∀ a, Gval_d M P R P G a (e a))
    (π : (N).Domain → (E).Domain) (pi : Function.Injective π)
    (pf : ∀ a y, (E).mem y (π a) ↔ ∃ b, (N).mem b a ∧ π b = y)
    (copies : ∀ p, Ct_copy_d zC order generic e p (π p))
variable {j : M.Domain → (N).Domain} (image : ∀ x, Ft_image_d Z order generic x (j x))
local_alias "ZE" => preserves_zf_l (ct_order_l Z carrier order) Z generic
local_alias "ZN" => ZFC.models_zf_l (ft_models_zfc_l zC hw rank (Ct_carrier_d.refines_l I carrier) order generic)

include hw woodin rank carrier ei ef ground pf copies image in
/-- 取值为 θ 以下序数的函数，在测度一侧有一张地面图给出相应的塔代表。 -/
theoremₛ ct_rep_rows_l {D U β θ W f} (ultra : FilterZF.Maximal_d (ℳ := M) D U)
    (complete : Ed_complete_d β D U) (low : M.mem δ β)
    (above : M.mem δ θ) (reg : M.IsRegularCardinal I θ) (rW : V_d I θ W)
    (fix : π (j θ) = e θ) (fn : Fn0_d D θ f) :
    ∃ F L, Fn0_d D W F ∧ M.mem L U ∧ ∀ x y, M.mem x L → Rd_entry_d x y f →
      ∃ r : Ft_rep_m I G, Rd_entry_d x r.graph F ∧ π (ft_class_l Z order generic r) = e y := by
  let J := kp_pair_l (ZF.modelsKP ZE)
  have elem : Pe_d j := ct_embedding_l zC hw rank carrier order generic image
  have sub : M.MemberSubset θ W := fun _ h => ZF.v_ordinal_mem_l I Z rW h
  have jsub : (N).MemberSubset (j θ) (j W) := by
    transferₛ from sub via elem reading Formula.satisfies_subset_iff
  obtain ⟨A,q,C,L,T,b,qu,is,fw,bk⟩ := ct_rank_collapse_l zC hw woodin rank carrier order generic e ei ef
    ground above reg rW (image W)
  have tr := ct_image_transitive_l zC hw rank carrier order generic (v_transitive_l I rW) (image W)
  have onto y (hy : M.mem y θ) : ∃ t a, (E).mem t (e W) ∧ Rd_entry_d t a q ∧ Rd_entry_d a (e y) b := by
    have yt := (image_member_l e ei ef).mpr hy
    rw [← fix] at yt
    obtain ⟨p,hp,py⟩ := (pf _ _).mp yt
    obtain ⟨v,_,cv⟩ := fw p (jsub p hp)
    have eq := (copies p).unique_l zC order generic e ZE
      ⟨θ,W,j W,A,q,C,L,T,b,rW,image W,tr,qu,is,fun r hr => (fw r hr).imp fun _ hy => hy.2,bk,cv⟩
    obtain ⟨a,⟨r,hr,_,ra⟩,av⟩ := cv
    exact ⟨_,a,(image_member_l e ei ef).mpr hr.1,ra,(eq.symm.trans py) ▸ av⟩
  let ρ : Env (E) 3 := ⟨[e f,q,b].get,fun _ => q⟩
  let φ : BinarySchema 3 := {code := closedₛ set! (t x f q b) ⟪∃ a y,
    ⌜rd_entry0_m⌝ₚ(x,y,f) ∧ ⌜rd_entry0_m⌝ₚ(t,a,q) ∧ ⌜rd_entry0_m⌝ₚ(a,y,b)⟫}
  have read x t : φ.denote ρ x t ↔ ∃ a y, Rd_entry_d x y (e f) ∧ Rd_entry_d t a q ∧ Rd_entry_d a y b := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l ZE.1]
    rfl
  have efun := (fe_fn_image_l Z.1 ZE.1 e ei ef _ _ _).mp fn
  have edge x y := (image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Z)) ZE.1 x y f).mp
  obtain ⟨H,h,pick⟩ := ZFC.uniformize_formula_l J (preserves_zfc_l (ct_order_l Z carrier order) zC generic)
    φ ρ (X := e D) (Y := e W) (by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := (ef _ _).mp ha
      obtain ⟨y,hy,xy⟩ := fn.2.1 x hx
      obtain ⟨t,c,ht,tc,cy⟩ := onto y hy
      exact ⟨t,ht,(read _ _).mpr ⟨c,e y,edge x y xy,tc,cy⟩⟩)
  obtain ⟨F,B,ff,bu,law⟩ := ct_normalize_l zC hw woodin rank carrier order generic e ei ef ground
    ultra complete low (fn0_of_function_l (ZF.modelsKP ZE) h)
  refine ⟨F,B,ff,bu,fun x y hx xy => ?_⟩
  obtain ⟨t,_,xt⟩ := ff.2.1 x (fn.bound_l xy).1
  obtain ⟨a,v,xv,ta,av⟩ := (read _ _).mp (pick _ _ (law x t hx xt))
  obtain ⟨r,hr,eq⟩ := (qu.representatives _).mp (qu.function.bound_l ta).1
  obtain rfl := ei eq
  obtain rfl := (fn0_function_l (ZF.modelsKP ZE) efun).1.2 _ _ _ xv (edge x y xy)
  exact ⟨r,xt,(copies _).unique_l zC order generic e ZE
    ⟨θ,W,j W,A,q,C,L,T,b,rW,image W,tr,qu,is,fun p hp => (fw p hp).imp fun _ hy => hy.2,bk,
      a,⟨r,hr,rfl,ta⟩,av⟩⟩

include hw woodin rank carrier in
/-- 在同一个测度一集上，所有出现的代表有同一个真实条件作为定义域。 -/
theoremₛ ct_rep_condition_l {D U β W F L} (ultra : FilterZF.Maximal_d (ℳ := M) D U)
    (complete : Ed_complete_d β D U) (low : M.mem δ β) (ff : Fn0_d D W F) (lu : M.mem L U)
    (rows : ∀ x, M.mem x L → ∃ r : Ft_rep_m I G, Rd_entry_d x r.graph F) (gen : Generic_d M P R P G) :
    ∃ d B, M.mem d V ∧ M.mem B U ∧ M.MemberSubset B L ∧
      ∀ x, M.mem x B → ∀ r : Ft_rep_m I G, Rd_entry_d x r.graph F → r.condition = d := by
  obtainₛ Y, pow := ⟪𝒫(D)⟫
  obtainₛ (point) H, h, read := ⟪p ∈ P ↦ T ∈ Y | ∀ x, x ∈ T ↔
    (x ∈ D ∧ ∃ t, Rd_entry_d(x,t,F) ∧ Formula.satisfies_isDomain_iff(p,t))⟫ using I
  case value =>
    intro p _
    obtainₛ T, law := ⟪x ∈ D | ∃ t, Rd_entry_d(x,t,F) ∧ Formula.satisfies_isDomain_iff(p,t)⟫ using I
    exact ⟨T,(pow T).mpr (fun x hx => ((law x).mp hx).1),law,
      fun S hs => Z.1.eq_of_same_members T S fun x => (law x).trans (hs x).symm⟩
  obtain ⟨k,ki⟩ := ct_level_size_l zC hw woodin rank (A := P) (fun p hp => ((carrier p).mp hp).1.1)
  obtain ⟨C,cu,uniform⟩ := ct_pattern_l zC ultra complete low ki pow h
  obtain ⟨B,bu,bc,bl⟩ := ultra.1.2.2.2 C L cu lu
  obtain ⟨a,ab⟩ := ultra.2.1 B bu
  obtain ⟨s,as₀⟩ := rows a (bl a ab)
  have sp := (gen.proper _ s.generic).1
  obtain ⟨T,_,st⟩ := h.2.2 s.condition sp
  have law := ((read _ _).mp st).2
  have tu := (uniform a (bc a ab) _ _ st).mp ((law a).mpr
    ⟨(ff.bound_l as₀).1,s.graph,as₀,s.domain⟩)
  refine ⟨s.condition,B,((carrier _).mp sp).1.1,bu,bl,fun x xb r xr => ?_⟩
  obtain ⟨t,xt,dom⟩ := ((law x).mp ((uniform x (bc x xb) _ _ st).mpr tu)).2
  obtain rfl := (fn0_function_l (ZF.modelsKP Z) ff).1.2 x t _ xt xr
  exact Z.1.eq_of_same_members _ _ fun v => (r.domain v).trans (dom v).symm

private set_predicate Ct_pick_d / ct_pick_m (T S F x z) in M using Z, Z.1 :=
  ⟪(∃ t, Rd_entry_d(x,t,F) ∧ ct_fetch_sat_l(S,t,z)) ∨
    (∀ y ∈ T, ¬ ∃ t, Rd_entry_d(x,t,F) ∧ ct_fetch_sat_l(S,t,y))⟫

include hw woodin rank carrier ei ef ground pi pf copies image in
/-- 每个旧函数都与某个塔内函数匹配。塔内只在测度一侧以外才可能需要任意填值。 -/
theoremₛ ct_match_tower_l {D U β θ f} (ultra : FilterZF.Maximal_d (ℳ := M) D U)
    (complete : Ed_complete_d β D U) (low : M.mem δ β)
    (above : M.mem δ θ) (reg : M.IsRegularCardinal I θ) (fix : π (j θ) = e θ)
    (fn : Fn0_d D θ f) : ∃ g, Fn0_d (j D) (j θ) g ∧ Ct_match_d j π e U f g := by
  classical
  let CN := ft_models_zfc_l zC hw rank (Ct_carrier_d.refines_l I carrier) order generic
  let J := kp_pair_l (ZF.modelsKP ZN)
  have elem : Pe_d j := ct_embedding_l zC hw rank carrier order generic image
  obtain ⟨W,rW⟩ := ZF.v_exists_l I Z reg.isCardinal.1
  obtain ⟨F,L,ff,lu,rows⟩ := ct_rep_rows_l zC hw woodin rank carrier order generic e ei ef ground π pf
    copies image ultra complete low above reg rW fix fn
  obtain ⟨d,B,dv,bu,bl,same⟩ := ct_rep_condition_l zC hw woodin rank carrier ultra complete low ff lu
    (fun x xl => by
      obtain ⟨y,_,xy⟩ := fn.2.1 x (ultra.1.1 _ lu _ xl)
      obtain ⟨r,xr,_⟩ := rows x y xl xy
      exact ⟨r,xr⟩) generic
  obtain ⟨_,_,_,_,regular,_,_,_⟩ := id woodin
  obtain ⟨κ,K,kδ,rK,dk⟩ := (ZF.v_limit_mem_l I Z rank regular.isLimitOrdinal.2.2 d).mp dv
  obtain ⟨s,_,seed,_⟩ := ct_generic_seed_l zC hw regular.isLimitOrdinal rank carrier order generic
    (ZF.v_mem_l I Z rK rank kδ)
  let S := ft_class_l Z order generic s
  have jf : Fn0_d (j D) (j W) (j F) := by
    transferₛ from ff via elem using [Z.1,ZN.1] reading fn0_sat_l
  let ρ : Env (N) 3 := ⟨[j θ,S,j F].get,fun _ => S⟩
  let χ : BinarySchema 3 := {code := closedₛ set! (z x T S F) ⟪⌜ct_pick_m⌝ₚ(T,S,F,x,z)⟫}
  have read x z : χ.denote ρ x z ↔ Ct_pick_d (j θ) S (j F) x z := readₛ ct_pick_sat_l CN ..
  obtain ⟨g,fg,chosen⟩ := ZFC.uniformize_formula_l J CN χ ρ (X := j D) (Y := j θ) (by
    intro x _
    by_cases h : ∃ y, (N).mem y (j θ) ∧ ∃ t, Rd_entry_d x t (j F) ∧ Ct_fetch_d (M := N) S t y
    · obtain ⟨y,hy,law⟩ := h
      exact ⟨y,hy,(read x y).mpr (.inl law)⟩
    · exact ⟨j δ,(ct_image_mem_l zC carrier order generic image).mpr above,
        (read _ _).mpr (.inr fun y hy law => h ⟨y,hy,law⟩)⟩)
  refine ⟨g,fn0_of_function_l (ZF.modelsKP ZN) fg,B,bu,fun x y xb xy => ?_⟩
  obtain ⟨r,xr,eq⟩ := rows x y (bl x xb) xy
  have rk := (same x xb r xr).symm ▸ dk
  obtain ⟨func,fetch⟩ := ct_seed_fetch_l zC hw rank carrier order generic s seed rK r rk _ (image _)
  have edge : Rd_entry_d (j x) (j r.graph) (j F) := by
    transferₛ from xr via elem using [Z.1,ZN.1] reading rd_entry0_sat_l
  obtain ⟨z,_,xz⟩ := fg.2.2 _ ((ct_image_mem_l zC carrier order generic image).mpr (fn.bound_l xy).1)
  refine ⟨z,xz,?_⟩
  rcases (read _ _).mp (chosen _ _ xz) with ⟨t,xt,v⟩ | empty
  · obtain rfl := (fn0_function_l (ZF.modelsKP ZN) jf).1.2 _ _ _ xt edge
    exact (congrArg π (v.unique_l ZN func fetch)).trans eq
  · have yt := (image_member_l e ei ef).mpr (fn.bound_l xy).2
    rw [← fix,← eq] at yt
    obtain ⟨p,pt,he⟩ := (pf _ _).mp yt
    exact (empty p pt ⟨_,edge,(pi he).symm ▸ fetch⟩).elim

end YesMetaZFC.SetTheory.Stationary
