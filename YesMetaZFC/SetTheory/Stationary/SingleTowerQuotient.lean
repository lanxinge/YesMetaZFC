import YesMetaZFC.SetTheory.Stationary.SingleTowerComparison
open scoped YesMetaZFC.Tactic.Slim

/-! # 序数商的坍塌值逐点固定

把匹配关系实现在同一强迫扩张中。序数刚性的最小反例论证只用扩张内
分离和基础，完全不要求强迫前后的模型在外部良基。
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

private theoremₛ ct_rigid_l (z : M.Models ZF) {θ B} (ord : M.IsOrdinal θ)
    (left : ∀ a, M.mem a θ → ∃ b, M.mem b θ ∧ Rd_entry_d a b B)
    (right : ∀ b, M.mem b θ → ∃ a, M.mem a θ ∧ Rd_entry_d a b B)
    (strict : ∀ {a b c d}, Rd_entry_d a b B → Rd_entry_d c d B → (M.mem a c ↔ M.mem b d))
    {a b} (at₀ : M.mem a θ) (bt : M.mem b θ) (ab : Rd_entry_d a b B) : a = b := by
  classical
  obtainₛ A, bad := ⟪x ∈ θ | ∃ y ∈ θ, Rd_entry_d(x,y,B) ∧ x ≠ y⟫
  apply Classical.byContradiction
  intro ne
  obtain ⟨x,hx,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP z) ⟨a,(bad a).mpr ⟨at₀,b,bt,ab,ne⟩⟩
  obtain ⟨xt,y,yt,xy,no⟩ := (bad x).mp hx
  have fixed c d (cx : M.mem c x) (dt : M.mem d θ) (cd : Rd_entry_d c d B) : c = d := by
    exact Classical.byContradiction fun ne => min c ((bad c).mpr
      ⟨ord.transitive x xt c cx,d,dt,cd,ne⟩) cx
  apply no
  apply z.1.eq_of_same_members
  intro c
  constructor
  · intro cx
    obtain ⟨d,dt,cd⟩ := left c (ord.transitive x xt c cx)
    exact (fixed c d cx dt cd).symm ▸ (strict cd xy).mp cx
  · intro cy
    obtain ⟨d,_,dc⟩ := right c (ord.transitive y yt c cy)
    have dx := (strict dc xy).mpr cy
    exact (fixed d c dx (ord.transitive y yt c cy) dc) ▸ dx

include hw woodin rank carrier ei ef ground pi pf copies image in
/-- 任意匹配的一对代表，在两个商中得到的标签坍塌到同一序数。 -/
theoremₛ ct_match_label_l {D U β θ H q}
    (ultra : FilterZF.Maximal_d (ℳ := M) D U) (complete : Ed_complete_d β D U) (low : M.mem δ β)
    (above : M.mem δ θ) (reg : M.IsRegularCardinal I θ) (fix : π (j θ) = e θ)
    (h : Rq_ordinal_quotient_d Z D θ U H θ q)
    {f g a b} (fa : Rd_entry_d f a q) (gb : Rd_entry_d g b (j q))
    (matched : Ct_match_d j π e U f g) : e a = π b := by
  let k := ZF.modelsKP Z
  let kn := ZF.modelsKP ZN
  have ze := ZE
  let ke := ZF.modelsKP ze
  let J := kp_pair_l ke
  obtain ⟨_,h'⟩ := ct_quotient_image_l zC hw rank carrier order generic image ultra h
  obtain ⟨T,t,trace⟩ := ct_trace_table_l zC hw woodin rank carrier order generic e ei ef ground π pf copies image D
  have em {x y} := @image_member_l M (E) e ei ef x y
  have pm {x y} := @image_member_l (N) (E) π pi pf x y
  have old {x y r} := image_entry_iff_l e ei ef (KP.exists_pair k) ZE.1 x y r
  have new {x y r} := image_entry_iff_l π pi pf (KP.exists_pair kn) ZE.1 x y r
  have bt {g b} (gb : Rd_entry_d g b (j q)) : (E).mem (π b) (e θ) :=
    fix ▸ pm.mpr (h'.function.output_mem_of_pairMember gb)
  let p := e q
  let r := π (j q)
  let W := e U
  obtainₛ B, rel, law := ⟪a, b ∈ (e θ) | ∃ f g, Rd_entry_d(f,a,p) ∧ Rd_entry_d(g,b,r) ∧
    ∃ L ∈ W, ∀ x ∈ L, ∃ y v, Rd_entry_d(x,y,f) ∧ Rd_entry_d(x,v,T) ∧ Rd_entry_d(v,y,g)⟫ using J
  have pair {f g a b} (fa : Rd_entry_d f a q) (gb : Rd_entry_d g b (j q))
      (joint : Ct_match_d j π e U f g) : Rd_entry_d (e a) (π b) B := by
    obtain ⟨L,lu,agree⟩ := joint
    have ff := fn0_of_function_l k ((h.space _).mp (h.function.input_mem_of_pairMember fa))
    refine (law _ _).mpr ⟨em.mpr (h.function.output_mem_of_pairMember fa),bt gb,e f,π g,old.mp fa,
      new.mp gb,e L,em.mpr lu,fun x hx => ?_⟩
    obtain ⟨x,xl,rfl⟩ := (ef _ _).mp hx
    have xd := ultra.1.1 L lu x xl
    obtain ⟨y,_,xy⟩ := ff.2.1 x xd
    obtain ⟨v,xv,eq⟩ := agree x y xl xy
    exact ⟨e y,π (j x),old.mp xy,trace x xd,eq ▸ new.mp xv⟩
  have read {a b} (ab : Rd_entry_d a b B) :
      ∃ f g x y, Rd_entry_d f x q ∧ Rd_entry_d g y (j q) ∧ Ct_match_d j π e U f g ∧ e x = a ∧ π y = b := by
    obtain ⟨_,_,F,G,Fx,Gy,L,lu,agree⟩ := (law _ _).mp ab
    obtain ⟨f,x,fx,rfl,rfl⟩ := (image_entries_l e ef h.function.1.1 _ _).mp Fx
    obtain ⟨g,y,gy,rfl,rfl⟩ := (image_entries_l π pf h'.function.1.1 _ _).mp Gy
    obtain ⟨A,au,rfl⟩ := (ef _ _).mp lu
    have ff := fn0_of_function_l k ((h.space _).mp (h.function.input_mem_of_pairMember fx))
    have gf := fn0_of_function_l kn ((h'.space _).mp (h'.function.input_mem_of_pairMember gy))
    have gE := (fe_fn_image_l ZN.1 ZE.1 π pi pf _ _ _).mp gf
    have fE := (fe_fn_image_l Z.1 ZE.1 e ei ef _ _ _).mp ff
    refine ⟨f,g,x,y,fx,gy,⟨A,au,fun i v ia iv => ?_⟩,rfl,rfl⟩
    have iD := ultra.1.1 _ au _ ia
    obtain ⟨u,w,iu,iw,wu⟩ := agree _ (em.mpr ia)
    obtain rfl := (fn0_function_l ke fE).1.2 _ _ _ iu (old.mp iv)
    obtain rfl := (fn0_function_l ke t).1.2 _ _ _ iw (trace i iD)
    obtain ⟨z,_,iz⟩ := gf.2.1 _ ((ct_image_mem_l zC carrier order generic image).mpr iD)
    exact ⟨z,iz,(fn0_function_l ke gE).1.2 _ _ _ (new.mp iz) wu⟩
  refine ct_rigid_l ZE ((image_ordinal_kp_iff_l e ei ef k ke).mp h.ordinal)
    ?_ ?_ ?_ (em.mpr (h.function.output_mem_of_pairMember fa)) (bt gb) (pair fa gb matched)
  · intro x xt
    obtain ⟨a,at₀,rfl⟩ := (ef _ _).mp xt
    obtain ⟨f,fh,fa⟩ := h.onto a at₀
    obtain ⟨g,gf,ag⟩ := ct_match_tower_l zC hw woodin rank carrier order generic e ei ef ground π pi pf copies image
      ultra complete low above reg fix (fn0_of_function_l k ((h.space f).mp fh))
    obtain ⟨b,_,gb⟩ := h'.function.2.2 g ((h'.space g).mpr (fn0_function_l kn gf))
    exact ⟨π b,bt gb,pair fa gb ag⟩
  · intro y yt
    rw [← fix] at yt
    obtain ⟨b,bt',rfl⟩ := (pf _ _).mp yt
    obtain ⟨g,gh,gb⟩ := h'.onto b bt'
    obtain ⟨f,ff,ag⟩ := ct_match_ground_l zC hw woodin rank carrier order generic e ei ef ground π pi pf copies image
      ultra complete low fix (fn0_of_function_l kn ((h'.space g).mp gh))
    obtain ⟨a,at₀,fa⟩ := h.function.2.2 f ((h.space f).mpr (fn0_function_l k ff))
    exact ⟨e a,em.mpr at₀,pair fa gb ag⟩
  · intro _ _ _ _ xy zw
    obtain ⟨_,_,_,_,fx,gy,a₁,rfl,rfl⟩ := read xy
    obtain ⟨_,_,_,_,hz,iw,a₂,rfl,rfl⟩ := read zw
    exact ct_match_order_l zC hw woodin rank carrier order generic e ei ef π pi pf image
      ultra complete low h fx hz gy iw a₁ a₂

end YesMetaZFC.SetTheory.Stationary
