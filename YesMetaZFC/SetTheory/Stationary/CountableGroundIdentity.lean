import YesMetaZFC.SetTheory.Stationary.CountableRankConstants
import YesMetaZFC.SetTheory.Stationary.FullExtensionRecursion

/-! # 低塔秩坍塌逐点恢复实际地面集合 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (hZFC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
  (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
local notation "N" => cr_structure_l hZFC h
local notation "N₁" => ft_structure_l (ZFC.models_zf_l hZFC) h.order h.generic
local notation "NZ" => ZFC.models_zf_l (cr_models_zfc_l hZFC h)
local notation "k" => cr_to_high_l (ZFC.models_zf_l hZFC) h.order h.generic ω η
local notation "I₁" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (cr_models_zfc_l hZFC h)))

/-- 种子在原始低塔秩段形成的传递副本，经扩张内部成员递归识别为字面的检查像。 -/
theorem cr_rank_ground_identity_l (hE : E.Models ZF)
    (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (lim : M.IsLimitOrdinal m) {A q C S j D f : E.Domain} (quot : Fe_quotient_d Z (G := G) e W A q C S)
    {b : (N).Domain} (ib : Cr_image_d hZFC h W b) (tb : (N).TransitiveSet b)
    (td : E.TransitiveSet D) (rel : Cr_rank_iso_d hZFC h e q j f D b)
    {T : M.Domain} (hT : M.mem T W) (tr : M.TransitiveSet T)
    {p B F : (N).Domain} {r : Ft_rep_m I G} (seed : Ft_seed_d I T r)
    (eq : ft_class_l Z h.order h.generic r = (k) p)
    (hp : (N).mem p b) (hB : (N).mem B b) (hF : (N).mem F b)
    (trans : (N₁).TransitiveSet ((k) B))
    (mc : Mc_iso_d (M := N₁) (ft_class_l Z h.order h.generic r) ((k) B) ((k) F)) :
    (∀ a, M.mem a T → ∃ z, Cr_rank_copy_d hZFC h e q j f z (e a) ∧
         Ft_copy_d hZFC h.order h.generic ((k) F) a ((k) z)) ∧
    ∀ a z x, M.mem a T → Cr_rank_copy_d hZFC h e q j f z x →
      Ft_copy_d hZFC h.order h.generic ((k) F) a ((k) z) → x = e a := by
  let u := ZF.modelsKP hE
  have Z₁ := ZFC.models_zf_l (ft_models_zfc_l hZFC h.omega h.rank (Ft_carrier_d.refines_l _ h.carrier) h.order h.generic)
  obtain ⟨P',pP⟩ := (rel.left _).mp hp
  obtain ⟨B',bB⟩ := (rel.left _).mp hB
  obtain ⟨F',fF⟩ := (rel.left _).mp hF
  let nb : Nonempty {p // (N).mem p b} := ⟨⟨p,hp⟩⟩
  let nd : Nonempty {x // E.mem x D} := ⟨⟨P',(rel.right _).mpr ⟨p,pP⟩⟩⟩
  have move {d} (φ : Formula 1 d) (cl : φ.FreeClosed) (delta : φ.IsDelta0)
      (σ : Env (N) d) (τ : Env E d)
      (images : ∀ i, Cr_rank_copy_d hZFC h e q j f (σ.bound i) (τ.bound i)) :
      Formula.satisfies (⟨fun i => (k) (σ.bound i),fun i => (k) (σ.free i)⟩ : Env (N₁) d) φ ↔
      Formula.satisfies τ φ :=
    (cr_project_elementary_l hZFC h φ cl σ _ (fun _ => rfl)).trans
      (rel.delta_l hZFC h tb td nb nd φ cl delta σ τ images)
  let σ : Env (N) 3 := ⟨Fin.cases p (Fin.cases B (fun _ => F)),fun _ => p⟩
  let τ : Env E 3 := ⟨Fin.cases P' (Fin.cases B' (fun _ => F')),fun _ => P'⟩
  let ν : Env (N₁) 3 := ⟨fun i => (k) (σ.bound i),fun i => (k) (σ.free i)⟩
  have fn₁ : Fn0_d (M := N₁) ((k) p) ((k) B) ((k) F) := eq ▸ mc.function
  have fnF := (fn0_sat_l hE.1 τ (.bound 0) (.bound 1) (.bound 2)).mp
    ((move (fn0_m (.bound 0) (.bound 1) (.bound 2)) (fn0_m_freeClosed _ _ _ rfl rfl rfl) (fn0_delta_l ..)
      σ τ (Fin.cases pP (Fin.cases bB (fun _ => fF)))).mp
      ((fn0_sat_l Z₁.1 ν (.bound 0) (.bound 1) (.bound 2)).mpr fn₁))
  have entry {x y : (N).Domain} {x' y' : E.Domain}
      (hx : Cr_rank_copy_d hZFC h e q j f x x') (hy : Cr_rank_copy_d hZFC h e q j f y y') :
      Rd_entry_d (M := N₁) ((k) x) ((k) y) ((k) F) ↔ Rd_entry_d x' y' F' := by
    let σ : Env (N) 3 := ⟨Fin.cases x (Fin.cases y (fun _ => F)),fun _ => x⟩
    let τ : Env E 3 := ⟨Fin.cases x' (Fin.cases y' (fun _ => F')),fun _ => x'⟩
    let ν : Env (N₁) 3 := ⟨fun i => (k) (σ.bound i),fun i => (k) (σ.free i)⟩
    exact (rd_entry0_sat_l Z₁.1 ν (.bound 0) (.bound 1) (.bound 2)).symm.trans
      ((move (rd_entry0_m (.bound 0) (.bound 1) (.bound 2)) (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl)
        (rd_entry0_delta_l ..) σ τ (Fin.cases hx (Fin.cases hy (fun _ => fF)))).trans
        (rd_entry0_sat_l hE.1 τ (.bound 0) (.bound 1) (.bound 2)))
  obtain ⟨J,fnJ,readJ⟩ := cr_rank_constant_map_l hZFC h hE e inj full lim quot ib rel hT tr
  have retarget x y (xy : Rd_entry_d x y J) : E.mem y P' := by
    obtain ⟨a,z,ha,_,iz,zy⟩ := (readJ x y).mp xy
    exact (rel.compare z p y P' zy pP).2.mp ((cr_to_high_member_l Z h.order h.generic ω η z p).mp
      (eq ▸ (ft_seed_exact_l hZFC h.omega h.rank h.carrier h.order h.generic seed ((k) z)).mpr ⟨a,ha,iz⟩))
  let g := fnJ.retarget_l retarget
  obtain ⟨H,comp⟩ := cp0_exists_l u g fnF
  have readH a (ha : M.mem a T) x : Rd_entry_d (e a) x H ↔
      ∃ z, Cr_rank_copy_d hZFC h e q j f z x ∧ Ft_copy_d hZFC h.order h.generic ((k) F) a ((k) z) := by
    obtain ⟨v,_,av⟩ := g.2.1 (e a) ((image_member_l e inj full).mpr ha)
    obtain ⟨c,p,_,ec,ip,pv⟩ := (readJ _ _).mp av
    cases inj ec
    constructor
    · intro ax
      have vx := (comp.value_l g fnF av).mp ax
      have xD := (rel.right B').mpr ⟨B,bB⟩
      obtain ⟨z,zx⟩ := (rel.right _).mp (td B' xD x (fnF.bound_l vx).2)
      exact ⟨z,zx,⟨(k) p,ip,(entry pv zx).mpr vx⟩⟩
    · rintro ⟨z,zx,p' ,jp,p'z⟩
      have ep := (ft_image_eq_l Z h.order h.generic (fun _ hq => ft_generic_point_l Z h.carrier h.generic hq) jp ip).mpr rfl
      exact (comp.value_l g fnF av).mpr ((entry pv zx).mp (ep ▸ p'z))
  have pred := (ft_seed_iso_copy_l hZFC h.omega h.rank h.order h.generic (Ft_carrier_d.refines_l _ h.carrier) seed trans mc).2.2
  have equation a x (ax : Rd_entry_d a x H) y : E.mem y x ↔ ∃ b, E.mem b a ∧ Rd_entry_d b y H := by
    obtain ⟨c,hc,rfl⟩ := (full T a).mp (comp.1.bound_l ax).1
    obtain ⟨z,zx,copy⟩ := (readH c hc x).mp ax
    constructor
    · intro yx
      obtain ⟨v,vy⟩ := (rel.right _).mp (td x ((rel.right _).mpr ⟨z,zx⟩) y yx)
      obtain ⟨d,dc,dv⟩ := (pred c ((k) z) copy ((k) v)).mp
        ((cr_to_high_member_l Z h.order h.generic ω η v z).mpr ((rel.compare v z y x vy zx).2.mpr yx))
      exact ⟨e d,(image_member_l e inj full).mpr dc,(readH d (tr c hc d dc) y).mpr ⟨v,vy,dv⟩⟩
    · rintro ⟨b,bc,by'⟩
      obtain ⟨d,dc,rfl⟩ := (full c b).mp bc
      obtain ⟨v,vy,dv⟩ := (readH d (tr c hc d dc) y).mp by'
      exact (rel.compare v z y x vy zx).2.mp ((cr_to_high_member_l Z h.order h.generic ω η v z).mp
        ((pred c ((k) z) copy ((k) v)).mpr ⟨d,dc,dv⟩))
  have tr' : E.TransitiveSet (e T) := by
    intro a ha b hb
    obtain ⟨c,hc,rfl⟩ := (full T a).mp ha
    obtain ⟨d,hd,rfl⟩ := (full c b).mp hb
    exact (full T (e d)).mpr ⟨d,tr c hc d hd,rfl⟩
  have id := fe_recursion_identity_l hE tr' comp.1 equation
  constructor
  · intro a ha
    obtain ⟨x,_,ax⟩ := comp.1.2.1 (e a) ((image_member_l e inj full).mpr ha)
    exact (id _ _ ax) ▸ (readH a ha x).mp ax
  · exact fun a z x ha zx cp => id (e a) x ((readH a ha x).mpr ⟨z,zx,cp⟩)

/-- 同一个低塔坍塌同时包含地面传递窗口和这扇窗口内的真实泛型限制。 -/
theorem cr_rank_ground_generic_l (hE : E.Models ZF)
    (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (lim : M.IsLimitOrdinal m) {A q C S j D f : E.Domain} (quot : Fe_quotient_d Z (G := G) e W A q C S)
    {b t : (N).Domain} (ib : Cr_image_d hZFC h W b) (rank : V_d I₁ t b)
    (nb : Nonempty {p // (N).mem p b}) (model : (rt_model_l b nb).Models ZFC)
    (td : E.TransitiveSet D) (rel : Cr_rank_iso_d hZFC h e q j f D b)
    (s : Cr_stage_m Z ω η) {T Q : M.Domain} (hT : M.mem T s.set) (tr : M.TransitiveSet T)
    (hQ : M.mem Q T) (conditions : M.MemberSubset Q P) :
    E.MemberSubset (e T) D ∧ ∃ H, E.mem H D ∧ ∀ y, E.mem y H ↔ ∃ a, M.mem a Q ∧ G a ∧ e a = y := by
  obtain ⟨p,B,F,g,r,hp,hB,hF,hg,seed,eq,trans,mc,read⟩ :=
    cr_ground_generic_l hZFC h s hT tr hQ conditions ib rank nb model
  have δm := lim.1.transitive ρ h.below s.height (h.bound _ _ s.edge)
  have hTW := (v_transitive_l I h.rank) s.set (ZF.v_mem_l I Z s.rank h.rank δm) T hT
  have id := cr_rank_ground_identity_l hZFC h hE e inj full lim quot ib (v_transitive_l I₁ rank)
    td rel hTW tr seed eq hp hB hF trans mc
  refine ⟨?_,?_⟩
  · intro y hy
    obtain ⟨a,ha,rfl⟩ := (full T y).mp hy
    obtain ⟨p,px,_⟩ := id.1 a ha
    exact (rel.right _).mpr ⟨p,px⟩
  · obtain ⟨H,gH⟩ := (rel.left g).mp hg
    have HD := (rel.right _).mpr ⟨g,gH⟩
    refine ⟨H,HD,fun y => ⟨?_,?_⟩⟩
    · intro hy
      obtain ⟨z,zy⟩ := (rel.right _).mp (td H HD y hy)
      obtain ⟨a,ha,ga,za⟩ := (read ((k) z)).mp ((cr_to_high_member_l Z h.order h.generic ω η z g).mpr
        ((rel.compare z g y H zy gH).2.mpr hy))
      exact ⟨a,ha,ga,(id.2 a z y (tr Q hQ a ha) zy za).symm⟩
    · rintro ⟨a,ha,ga,rfl⟩
      obtain ⟨z,za,copy⟩ := id.1 a (tr Q hQ a ha)
      exact (rel.compare z g (e a) H za gH).2.mp ((cr_to_high_member_l Z h.order h.generic ω η z g).mp
        ((read ((k) z)).mpr ⟨a,ha,ga,copy⟩))

end YesMetaZFC.SetTheory.Stationary
