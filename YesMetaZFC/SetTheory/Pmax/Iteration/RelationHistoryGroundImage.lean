import YesMetaZFC.SetTheory.Pmax.Iteration.RelationArchiveWindow
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationSuccessorImage

/-! # 实际迭代及坏窗口在成员满外层中的原像 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)
variable (e : M.Domain → N.Domain) (ei : Function.Injective e)
variable (ef : ∀ x y, N.mem y (e x) ↔ ∃ a, M.mem a x ∧ e a = y)
local notation "K" => ZF.modelsKP Z
local notation "L" => ZF.modelsKP W
local notation "I" => kp_pair_l K
local notation "I'" => kp_pair_l L
include ei ef

/-- 在任意旧阶段长上运输全部原行、初等腿、实际后继滤子及极限覆盖。
    新背景的旧表成员都来自原表，源内闭性只用来取得后继前驱的原生外延性。 -/
theorem il_iteration_image_l {ω α T Q G z κ J H c X R : M.Domain}
    (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω)) (diag : It_diagram_d I ω α T Q G)
    (linear : ∀ k i, M.mem i α → M.mem k i → Rd_entry_d k i T)
    (root : Rd_entry_d z c Q) (src : Smdl_d I c X R)
    (ext : Extensional (smdl_structure_l I (R := R) src.2.1))
    (steps : Il_input_successors_d Z ω α Q G z κ J H) (limits : Il_input_limits_d Z α Q G) :
    It_diagram_d I' (e ω) (e α) (e T) (e Q) (e G) ∧
      (∀ k i, N.mem i (e α) → N.mem k i → Rd_entry_d k i (e T)) ∧
      Il_input_successors_d W (e ω) (e α) (e Q) (e G) (e z) (e κ) (e J) (e H) ∧
      Il_input_limits_d W (e α) (e Q) (e G) := by
  have mem {a b : M.Domain} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e ei ef
  have entry := image_entry_iff_l e ei ef (KP.exists_pair K) W.1
  have row {i a B V : N.Domain} (ia : Rd_entry_d i a (e Q)) (model : Smdl_d I' a B V) :
      ∃ j b A S, Rd_entry_d j b Q ∧ Smdl_d I b A S ∧ e j = i ∧ e b = a ∧ e A = B ∧ e S = V := by
    obtain ⟨j,b,jb,hj,rfl⟩ := (image_entries_l e ef diag.model_function.1 i a).mp ia
    obtain ⟨A,S,old⟩ := diag.models j b jb
    obtain ⟨hA,hS⟩ := smdl_unique_l I' (image_smdl_l e ei ef K L old) model
    exact ⟨j,b,A,S,jb,old,hj,rfl,hA,hS⟩
  have leg {i j f : N.Domain} (h : It_map_d (e G) i j f) :
      ∃ a b g, It_map_d G a b g ∧ e a = i ∧ e b = j ∧ e g = f := by
    obtain ⟨p,ip,pf⟩ := h
    obtain ⟨r,g,rg,rfl,eg⟩ := (image_entries_l e ef diag.map_function.1 p f).mp pf
    obtain ⟨a,b,rp⟩ := diag.order.relation r ((diag.map_domain r).mpr ⟨g,rg⟩)
    obtain ⟨ha,hb⟩ := kpair_injective_l N (image_kpair_l e ef rp) ip
    exact ⟨a,b,g,⟨r,rp,rg⟩,ha,hb,eg⟩
  have oldLeg {i j : M.Domain} {f : N.Domain} (h : It_map_d (e G) (e i) (e j) f) :
      ∃ g, It_map_d G i j g ∧ e g = f := by
    obtain ⟨a,b,g,ab,hi,hj,hf⟩ := leg h
    obtain rfl := ei hi
    obtain rfl := ei hj
    exact ⟨g,ab,hf⟩
  have value {F a : M.Domain} {b : N.Domain} (fn : M.IsSetFunction I F) (ab : Rd_entry_d (e a) b (e F)) :
      ∃ x, Rd_entry_d a x F ∧ e x = b := by
    obtain ⟨a',x,ax,ea,ex⟩ := (image_entries_l e ef fn.1 (e a) b).mp ab
    exact ⟨x,ei ea ▸ ax,ex⟩
  obtain ⟨D,pair⟩ := KP.exists_pair K Q G
  obtain ⟨S,tc⟩ := ZF.tc_exists_l I Z D
  have qS := tc.1 D tc.2.1 Q ((pair Q).mpr (.inl rfl))
  have gS := tc.1 D tc.2.1 G ((pair G).mpr (.inr rfl))
  have core := il_history_core0_archive_l Z tc.1 qS gS diag linear
  let ρ : Env M 5 := ⟨fun k => [S,α,T,Q,G].get k,fun _ => S⟩
  have core' := (il_history_core0_sat_l W.1 L (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mp
    ((delta0_image_l e ei ef (il_history_core0_delta_l ..) ρ).mp
      ((il_history_core0_sat_l Z.1 K ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mpr core))
  obtain ⟨diag',lin'⟩ := Il_history_core0_d.read_l W (image_transitive_l e ef tc.1) (mem.mpr gS) core' (by
    intro i j f a A U b B V ij ia jb src' dst'
    obtain ⟨i₀,a₀,A₀,U₀,ia₀,ma,rfl,rfl,rfl,rfl⟩ := row ia src'
    obtain ⟨j₀,b₀,B₀,V₀,jb₀,mb,rfl,rfl,rfl,rfl⟩ := row jb dst'
    obtain ⟨g,ig,rfl⟩ := oldLeg ij
    exact image_smap_l e ei ef Z W hw hw' ma mb (diag.elementary i₀ j₀ g a₀ A₀ U₀ b₀ B₀ V₀ ig ia₀ jb₀ ma mb))
  let σ : Env M 3 := ⟨fun k => [α,Q,G].get k,fun _ => α⟩
  have limit' := (il_input_limits0_iff_l W).mp
    ((il_input_limits0_sat_l W.1 L (image_env_l e σ) (.bound 0) (.bound 1) (.bound 2)).mp
      ((delta0_image_l e ei ef (il_input_limits0_delta_l ..) σ).mp
        ((il_input_limits0_sat_l Z.1 K σ (.bound 0) (.bound 1) (.bound 2)).mpr ((il_input_limits0_iff_l Z).mpr limits))))
  refine ⟨diag',lin',⟨⟨?_,?_⟩,?_⟩,limit'⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := (ef H p).mp hp
    obtain ⟨a,b,ab⟩ := steps.1.1 q hq
    exact ⟨e a,e b,image_kpair_l e ef ab⟩
  · intro x y z xy xz
    obtain ⟨a,b,ab,rfl,rfl⟩ := (image_entries_l e ef steps.1.1 x y).mp xy
    obtain ⟨d,ad,rfl⟩ := value steps.1 xz
    exact congrArg e (steps.1.2 a b d ab ad)
  · intro i k hi ik
    obtain ⟨i,iα,rfl⟩ := (ef α i).mp hi
    obtain ⟨k,_,rfl⟩ := (ef i k).mp ik.predecessor_mem
    let τ : Env M 2 := ⟨Fin.cases i (fun _ => k),fun _ => i⟩
    have succ : M.SuccessorOf i k := (KP.succ0_sat_l Z.1 τ (.bound 0) (.bound 1)).mp
      ((delta0_image_l e ei ef (KP.succ0_delta_l ..) τ).mpr
        ((KP.succ0_sat_l W.1 (image_env_l e τ) (.bound 0) (.bound 1)).mpr ik))
    obtain ⟨u,iu,verify⟩ := steps.2 i k iα succ
    refine ⟨e u,(entry i u H).mp iu,fun g μ K' a A S b B V f zg κg Jg ka ma ib mb kf => ?_⟩
    obtain ⟨a₀,A₀,S₀,ka₀,ma₀,ea,eA,eS⟩ :
        ∃ a₀ A₀ S₀, Rd_entry_d k a₀ Q ∧ Smdl_d I a₀ A₀ S₀ ∧ e a₀ = a ∧ e A₀ = A ∧ e S₀ = S := by
      obtain ⟨k₀,a₀,A₀,S₀,ka₀,ma₀,ek,ea,eA,eS⟩ := row ka ma
      exact ⟨a₀,A₀,S₀,ei ek ▸ ka₀,ma₀,ea,eA,eS⟩
    obtain ⟨i₀,b₀,B₀,V₀,ib₀,mb₀,ei₀,rfl,rfl,rfl⟩ := row ib mb
    have ib₀' := ei ei₀ ▸ ib₀
    subst a A S
    obtain ⟨p,zp,rfl⟩ := oldLeg zg
    obtain ⟨q,kq,rfl⟩ := oldLeg kf
    have ap := diag.elementary z k p c X R a₀ A₀ S₀ zp root ka₀ src ma₀
    obtain ⟨μ,κp,rfl⟩ := value ap.1.1.1 κg
    obtain ⟨J₀,Jp,rfl⟩ := value ap.1.1.1 Jg
    have srcExt : Rf_ext_d I X R := fun a ha b hb same => congrArg Subtype.val
      (ext.eq_of_same_members ⟨a,ha⟩ ⟨b,hb⟩ (fun x => same x.val x.property))
    have extA := Rf_ext_d.native_l I (ap.extensional_l Z hw src ma₀ srcExt) ma₀.2.1
    exact il_succ_image_l Z W e ei ef hw hw' ma₀ extA
      (verify p μ J₀ a₀ A₀ S₀ b₀ B₀ V₀ q zp κp Jp ka₀ ma₀ ib₀' mb₀ kq)

/-- 旧坏窗口随原历史一起进入任意成员满外层。旧阶段长和根无需先变可数。 -/
theorem il_bad_window_image_l {ω α z κ J i η c X R : M.Domain}
    (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω)) (src : Smdl_d I c X R)
    (ext : Extensional (smdl_structure_l I (R := R) src.2.1))
    (bad : Il_bad_window_d Z ω α z κ J i η c) :
    Il_bad_window_d W (e ω) (e α) (e z) (e κ) (e J) (e i) (e η) (e c) := by
  obtain ⟨T,Q,G,H,b,B,S,j,y,f,diag,linear,zα,empty,root,steps,limits,end',leg,last,model,ηy,down⟩ := bad
  obtain ⟨d,lin,succ,lim⟩ := il_iteration_image_l Z W e ei ef hw hw' diag linear root src ext steps limits
  have entry := image_entry_iff_l e ei ef (KP.exists_pair K) W.1
  obtain ⟨p,pr,pj⟩ := leg
  let ρ : Env M 5 := ⟨fun k => [ω,B,S,y,f].get k,fun _ => y⟩
  have down' := (il_descent0_sat_l W.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mp
    ((delta0_image_l e ei ef (il_descent0_delta_l ..) ρ).mp
      ((il_descent0_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mpr down))
  refine ⟨e T,e Q,e G,e H,e b,e B,e S,e j,e y,e f,d,lin,(image_member_l e ei ef).mpr zα,?_,
    (entry z c Q).mp root,succ,lim,image_successor_l (hEN := W.1) e ei ef Z.1 end',
    ⟨e p,image_kpair_l e ef pr,(entry p j G).mp pj⟩,(entry i b Q).mp last,
    image_smdl_l e ei ef K L model,(entry η y j).mp ηy,down'⟩
  intro x hx
  obtain ⟨a,ha,_⟩ := (ef z x).mp hx
  exact empty a ha

end YesMetaZFC.SetTheory.Pmax
