import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSkolemGap

/-! # 任意 K 内有限元运算表的闭包

输入是内部 ω 中编号、内部任意有限长的列。先在内模型中取整条 ω 链。
用实际列反射证明外部闭性，用同一条链的逐项产生证明外部最小性。
因而只在背景中估计种子大小，不要求内模型与背景计数一致。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u v
section
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)
  (e : M.Domain → N.Domain) (ei : Function.Injective e)
  (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
local_alias "k" => ZF.modelsKP Z
local_alias "l" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
local_alias "J" => kp_pair_l l
variable {ω X T D G A : M.Domain} (hw : M.IsOmega ω) (ho : N.IsOmega (e ω))
  (fn : M.IsSetFunctionFromTo I G D X)
include Z W ei full hw ho fn

theoremₛ dj_fc_value_l {B : M.Domain} (x : N.Domain) :
    Fc_value_d J (e ω) (e T) (e G) (e B) x ↔ ∃ y, Fc_value_d I ω T G B y ∧ e y = x := by
  constructor
  · rintro ⟨n,s,t,p,hn,fs,ht,tag,px⟩
    obtain_dep ⟨i,f,iw,f',rfl,rfl⟩ := image_finite_function_pull_l Z W e ei full hw ho hn fs
    obtain_dep ⟨t₀,ty,rfl⟩ := (full T _).mp ht
    obtain_dep ⟨a,b,rfl,rfl,ab⟩ := KP.kp_edge_reflect_l k l e ei full fn.1.1 px
    exact ⟨b,⟨i,f,t₀,a,iw,f',ty,(KP.kp_code_image_l k l e ei full).mp tag,ab⟩,rfl⟩
  · rintro ⟨y,⟨n,s,t,p,hn,fs,ht,tag,py⟩,rfl⟩
    exact ⟨e n,e s,e t,e p,(full ω _).mpr ⟨n,hn,rfl⟩,
      KP.kp_function_from_to_image_l k l e ei full fs,(full T _).mpr ⟨t,ht,rfl⟩,
      (KP.kp_code_image_l k l e ei full).mpr tag,KP.kp_edge_image_l k l e ei full py⟩

theoremₛ dj_fc_hull_l (sub : M.MemberSubset A X) :
    ∃ H, Fc_hull_d J (e ω) (e X) (e T) (e G) (e A) (e H) := by
  obtain_dep ⟨P,Q,H,_,hQ,zero,step,un,hull⟩ := ZF.fc_hull_chain_l I Z hw (T := T) fn sub
  have mem {x y : M.Domain} := image_member_l e ei full (a := x) (b := y)
  have up {i B : M.Domain} (hi : M.PairMember I i B Q) : N.PairMember J (e i) (e B) (e Q) :=
    KP.kp_edge_image_l k l e ei full hi
  have down {i B : N.Domain} (hi : N.PairMember J i B (e Q)) :=
    KP.kp_edge_reflect_l k l e ei full hQ.1.1 hi
  have un' : Cc_union_d J (e Q) (e H) := by
    intro x
    constructor
    · intro hx
      obtain_dep ⟨y,hy,rfl⟩ := (full H x).mp hx
      obtain_dep ⟨i,B,hi,hyB⟩ := (un y).mp hy
      exact ⟨e i,e B,up hi,mem.mpr hyB⟩
    · rintro ⟨i,B,hi,hx⟩
      obtain_dep ⟨j,U,rfl,rfl,hj⟩ := down hi
      obtain_dep ⟨y,hy,rfl⟩ := (full U x).mp hx
      exact mem.mpr ((un y).mpr ⟨j,U,hj,hy⟩)
  have zero' z (hz : ∀ x, ¬ N.mem x z) : N.PairMember J z (e A) (e Q) := by
    obtainₛ a, ha := ⟪∅[M]⟫
    have eq : e a = z := W.1.eq_of_same_members _ _ (fun x =>
      iff_of_false (fun hx => ((full a x).mp hx).elim fun y hy => ha y hy.1) (hz x))
    exact eq ▸ up (zero a ha)
  have succ {i j : M.Domain} (hij : N.SuccessorOf (e j) (e i)) : M.SuccessorOf j i := by
    let ρ : Env M 2 := (⟨fun _ => j,fun _ => j⟩ : Env M 1).push i
    exact (KP.succ0_sat_l k.1 ρ (.bound 1) .newest).mp
      ((delta0_image_l e ei full (KP.succ0_delta_l (.bound 1) .newest) ρ).mpr
        ((KP.succ0_sat_l l.1 (image_env_l e ρ) (.bound 1) .newest).mpr hij))
  refine ⟨H,KP.kp_sub_image_l e full hull.1,KP.kp_sub_image_l e full hull.2.1,?_,?_⟩
  · intro x value
    obtain_dep ⟨y,vy,rfl⟩ := (dj_fc_value_l Z W e ei full hw ho fn x).mp value
    exact mem.mpr (hull.2.2.1 y vy)
  intro B ab closed
  apply un'.subset_of_step_l J W ho (KP.kp_function_from_to_image_l k l e ei full hQ) zero' ab
  intro i j U V ij iu jv ub x xv
  obtain_dep ⟨i₀,U₀,rfl,rfl,u⟩ := down iu
  obtain_dep ⟨j₀,V₀,rfl,rfl,v⟩ := down jv
  obtain_dep ⟨y,hy,rfl⟩ := (full V₀ x).mp xv
  rcases (step i₀ j₀ U₀ V₀ (succ ij) u v y).mp hy with old | val
  · exact ub _ (mem.mpr old)
  exact closed _ (fc_value_mono_l J ub ((dj_fc_value_l Z W e ei full hw ho fn _).mpr ⟨y,val,rfl⟩))

end

variable {M : Structure.{u}} {ω μ V q : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : K.Domain → M.Domain)
include hw inf

theoremₛ dj_operation_cover_l {Y D G : K.Domain} (fn : K.IsSetFunctionFromTo J G D Y)
    (cv : Dj_core_d k ω V) (sm : M.CardinalLessOrEqual I V μ) (qy : M.mem q Y.val) :
    ∃ H, Dj_core_d k ω H ∧ M.CardinalLessOrEqual I H μ ∧ M.MemberSubset H Y.val ∧
      Fc_closed_d I ω ω G.val H ∧ M.mem q H ∧ ∀ z, M.mem z Y.val → M.mem z V → M.mem z H := by
  obtain_dep ⟨P,cp,sub,small,qp,all⟩ := dj_skolem_seed_l C hw inf Y.property cv sm qy
  let p : K.Domain := ⟨P,cp⟩
  let o : K.Domain := ⟨ω,dj_core_ordinal_l Z ω (hw.isOrdinal k)⟩
  have im := dj_core_inner_l Z ω
  obtain_dep ⟨H,hull⟩ := dj_fc_hull_l W Z e im.inj im.full (T := o) (A := p)
    (dj_core_omega_l Z hw) hw fn (fun x xp => sub x.val xp)
  have outside := KP.kp_function_from_to_image_l l k e im.inj im.full fn
  exact ⟨H.val,H.property,ZFC.fc_hull_bound_l I C hw inf outside inf.2 small hull,
    hull.2.1,hull.2.2.1,hull.1 q qp,fun z zy zv => hull.1 z (all z zy zv)⟩

end YesMetaZFC.SetTheory.InnerModel
