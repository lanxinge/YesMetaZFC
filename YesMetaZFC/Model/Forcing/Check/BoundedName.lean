import YesMetaZFC.Model.Forcing.Check.SupportBound

/-! # 地面集合的实际有界子集名称 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel SmallGraph
universe u
variable {M : Structure.{u}}

set_predicate Named_mem_d / named_mem_m (B R z b t a p) in M :=
  ⟪∃ s, check_sat_l(b,a,s) ∧ mem_force_sat_l(B,R,z,p,s,t)⟫

theorem named_mem_lower_l {B R z b t a : M.Domain} (O : Cond_order_d M B R z) :
    Lower_d M B R z (Named_mem_d B R z b t a) := by
  rintro p q hp qp ⟨s,hs,h⟩
  exact ⟨s,hs,(regular_mem_l O s t).1 p q hp qp h⟩

theorem named_mem_val_l (kp : M.Models KP) (sep : Sep_schema_d M)
    (wf : _root_.WellFounded M.mem)
    {B R z b t : M.Domain} (O : Cond_order_d M B R z) {U : M.Domain → Prop}
    (g : Generic_d M B R z U) (gb : U b) {Y : SG_set.{u}} (val : Val_d M B U t Y) (a : M.Domain) :
    (∃ p, U p ∧ Named_mem_d B R z b t a p) ↔ ground_map_l M wf a ∈ Y := by
  have hb := (g.proper b gb).1
  have eval {s} (hs : Check_d M b a s) := check_ground_val_l M kp sep wf hb gb hs
  constructor
  · rintro ⟨p,hp,s,hs,h⟩
    exact (val_mem_forcing_l O kp sep g (eval hs) val).mp ⟨p,hp,h⟩
  · intro h
    have ind : Mem_ind_d M := fun _ _ step a => wf.induction a step
    obtain_dep ⟨s,hs,_,_⟩ := check_weak_l M kp sep ind hb a
    obtain_dep ⟨p,hp,e⟩ := (val_mem_forcing_l O kp sep g (eval hs) val).mpr h
    exact ⟨p,hp,s,hs,e⟩

private theorem checked_catalog_l (kp : M.Models KP) (sep : Sep_schema_d M) (ind : Mem_ind_d M)
    {B b : M.Domain} (hb : M.mem b B) (A : M.Domain) :
    ∃ F K S, Check_graph_d M b F ∧ Supp_d M B S ∧ M.MemberSubset K S ∧
      (∀ s, M.mem s K ↔ ∃ a, M.mem a A ∧ Rd_entry_d a s F) ∧
      ∀ a, M.mem a A → ∃ s, Rd_entry_d a s F := by
  obtain_dep ⟨v,hv,nv,_⟩ := check_weak_l M kp sep ind hb A
  obtain_dep ⟨F,hF,Av⟩ := hv
  obtain_dep ⟨S,vS,hS⟩ := nv
  let ρ : Env M 2 := ⟨Fin.cases A (fun _ => F),fun _ => A⟩
  let φ : UnarySchema 2 := { code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m .newest (.bound 1) (.bound 3)) }
  have sat s : φ.denote ρ s ↔ ∃ a, M.mem a A ∧ Rd_entry_d a s F := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,rd_entry0_sat_l kp.1]
    rfl
  obtain_dep ⟨K,hK⟩ := sep φ ρ S
  refine_pack ⟨F,K,S,hF,hS,fun s hs => ((hK s).mp hs).1,fun s => (hK s).trans ?_,(hF.2 A v Av).1⟩
  refine (and_congr_right fun _ => sat s).trans ⟨And.right,?_⟩
  rintro ⟨a,ha,as⟩
  obtain_dep ⟨p,c⟩ := (kp_pair_l kp).total s b
  have pv := ((hF.2 A v Av).2 p).mpr ⟨a,s,ha,as,c⟩
  exact ⟨(supp_entry_l M hS vS (show Entry_d M s b v from ⟨p,c,pv⟩)).1,a,ha,as⟩

/-- 在一个闭支撑上分离加权检查名。被实际滤子接受的旧元素恰是新名称的值。 -/
theorem check_subset_name_l (kp : M.Models KP) (sep : Sep_schema_d M) (wf : _root_.WellFounded M.mem)
    {B R z b A : M.Domain} {U : M.Domain → Prop} (g : Generic_d M B R z U) (gb : U b)
    {n} (φ : BinarySchema n) (ρ : Env M n) :
    ∃ t Y, Val_d M B U t Y ∧ ∀ y : SG_set.{u}, y ∈ Y ↔
      ∃ a, M.mem a A ∧ (∃ p, U p ∧ φ.denote ρ a p) ∧ ground_map_l M wf a = y := by
  have hb := (g.proper b gb).1
  have ind : Mem_ind_d M := fun _ _ step a => wf.induction a step
  obtain_dep ⟨F,K,S,hF,hS,low,hK,total⟩ := checked_catalog_l kp sep ind hb A
  obtain_dep ⟨P,hP⟩ := KP.kprod_exists_l kp K B
  let η := (ρ.push A).push F
  let e : Fin n → Term (n+6) := fun i => .bound ⟨i.val+6,by omega⟩
  let ψ : UnarySchema (n+2) := {
    code := closedₛ[by simp -implicitDefEqProofs [e,Definitional.Formula.FreeClosed]] .existsE (.existsE (Formula.existsMem (.bound 4)
      (.conj (kpair0_m (.bound 3) (.bound 2) (.bound 1))
        (.conj (rd_entry0_m .newest (.bound 2) (.bound 4)) (binary_pred_m φ e .newest (.bound 1)))))) }
  have sat q : ψ.denote η q ↔ ∃ s p a, M.mem a A ∧
      KPair_d M q s p ∧ Rd_entry_d a s F ∧ φ.denote ρ a p := by
    simp only [ψ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff,kpair0_sat_l kp.1,rd_entry0_sat_l kp.1,binary_pred_sat_l]
    cases ρ
    rfl
  obtain_dep ⟨t,ht⟩ := sep ψ η P
  have named : Name_d M B t := name_adjoin_l M (KP.exists_pair kp) (KP.exists_union kp) hS
    (fun q hq => by
      obtain_dep ⟨s,hs,p,hp,c⟩ := (hP q).mp ((ht q).mp hq).1
      exact ⟨s,p,c,low s hs,hp⟩)
  obtain_dep ⟨Y,val,_⟩ := val_exists_unique_l M wf (ground_setlike_l M) B U named
  refine ⟨t,Y,val,fun y => (val_mem_l M val).trans ⟨?_,?_⟩⟩
  · rintro ⟨s,p,⟨q,c,hq⟩,gp,sy⟩
    obtain_dep ⟨s',p',a,ha,c',as,h⟩ := (sat q).mp ((ht q).mp hq).2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M c c'
    have e := check_ground_val_l M kp sep wf hb gb (show Check_d M b a s from ⟨F,hF,as⟩)
    exact ⟨a,ha,⟨p,gp,h⟩,val_unique_l e sy⟩
  · rintro ⟨a,ha,⟨p,gp,h⟩,rfl⟩
    obtain_dep ⟨s,as⟩ := total a ha
    obtain_dep ⟨q,d⟩ := (kp_pair_l kp).total s p
    have qP := (hP q).mpr ⟨s,(hK s).mpr ⟨a,ha,as⟩,p,(g.proper p gp).1,d⟩
    exact ⟨s,p,⟨q,d,(ht q).mpr ⟨qP,(sat q).mpr ⟨s,p,a,ha,d,as,h⟩⟩⟩,gp,
      check_ground_val_l M kp sep wf hb gb (show Check_d M b a s from ⟨F,hF,as⟩)⟩

/-- 同一地面表池涵盖全部命名子集，并在一个闭支撑上解释。 -/
private theorem checked_subset_pool_l (kp : M.Models KP) (sep : Sep_schema_d M)
    (power : ∀ X, ∃ P, M.IsPowerSetOf P X) (wf : _root_.WellFounded M.mem)
    {B R z b A : M.Domain} (O : Cond_order_d M B R z) {U : M.Domain → Prop}
    (g : Generic_d M B R z U) (gb : U b) :
    ∃ H V, Supp_d M B V ∧ M.MemberSubset H V ∧ ∀ Y : SG_set.{u},
      (∃ s, M.mem s H ∧ Val_d M B U s Y) ↔
        (∃ s, Val_d M B U s Y) ∧ ∀ y, y ∈ Y → y ∈ ground_map_l M wf A := by
  have hb := (g.proper b gb).1
  have ind : Mem_ind_d M := fun _ _ step a => wf.induction a step
  obtain_dep ⟨F,K,S,hF,hS,low,hK,total⟩ := checked_catalog_l kp sep ind hb A
  obtain_dep ⟨P,hP⟩ := KP.kprod_exists_l kp K B
  obtain_dep ⟨H,hH⟩ := power P
  have rows {t p} (ht : M.mem t H) (hp : M.mem p t) :
      ∃ a, M.mem a K ∧ ∃ r, M.mem r B ∧ KPair_d M p a r := (hP p).mp ((hH t).mp ht p hp)
  have support {t} (ht : M.mem t H) : Name_d M B t := name_adjoin_l M (KP.exists_pair kp) (KP.exists_union kp) hS
    (fun p hp => by
      obtain_dep ⟨a,ha,r,hr,c⟩ := rows ht hp
      exact ⟨a,r,c,low a ha,hr⟩)
  obtain_dep ⟨V,hV⟩ := KP.exists_unionOfTwo kp S H
  have suppV : Supp_d M B V := by
    intro s hs p hp
    rcases (hV s).mp hs with hs | hs
    · obtain_dep ⟨a,r,c,ha,hr⟩ := hS s hs p hp
      exact ⟨a,r,c,(hV a).mpr (.inl ha),hr⟩
    · obtain_dep ⟨a,ha,r,hr,c⟩ := rows hs hp
      exact ⟨a,r,c,(hV a).mpr (.inl (low a ha)),hr⟩
  have checked {s} (hs : M.mem s K) : ∃ a, M.mem a A ∧ Val_d M B U s (ground_map_l M wf a) := by
    obtain_dep ⟨a,ha,as⟩ := (hK s).mp hs
    exact ⟨a,ha,check_ground_val_l M kp sep wf hb gb ⟨F,hF,as⟩⟩
  refine ⟨H,V,suppV,fun s hs => (hV s).mpr (.inr hs),fun Y => ⟨?_,?_⟩⟩
  · rintro ⟨s,hs,sv⟩
    refine ⟨⟨s,sv⟩,fun y hy => ?_⟩
    obtain_dep ⟨d,r,⟨p,c,hp⟩,_,dv⟩ := (val_mem_l M sv).mp hy
    obtain_dep ⟨a,ha,q,_,c'⟩ := rows hs hp
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M c c'
    obtain_dep ⟨x,hx,xv⟩ := checked ha
    exact (ground_map_full_l M wf A y).mpr ⟨x,hx,val_unique_l xv dv⟩
  · rintro ⟨⟨s,sv⟩,sub⟩
    let ρ : Env M 4 := ⟨fun n => [B,R,z,s].get n,fun _ => b⟩
    let φ : UnarySchema 4 := {
      code := closedₛ .existsE (.existsE (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
        (mem_force_m (.bound 3) (.bound 4) (.bound 5) .newest (.bound 1) (.bound 6)))) }
    have sat q : φ.denote ρ q ↔ ∃ a p, KPair_d M q a p ∧ Mem_force_d M B R z p a s := by
      simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
        kpair0_sat_l kp.1,mem_force_sat_l M kp.1]
      rfl
    obtain_dep ⟨T,hT⟩ := sep φ ρ P
    have tH : M.mem T H := (hH T).mpr (fun q hq => ((hT q).mp hq).1)
    obtain_dep ⟨X,tx,_⟩ := val_exists_unique_l M wf (ground_setlike_l M) B U (support tH)
    have eq : X = Y := SG_set.ext fun y => by
      constructor
      · intro hy
        obtain_dep ⟨a,p,⟨q,c,hq⟩,gp,av⟩ := (val_mem_l M tx).mp hy
        obtain_dep ⟨a',p',c',force⟩ := (sat q).mp ((hT q).mp hq).2
        obtain ⟨rfl,rfl⟩ := kpair_injective_l M c c'
        exact (val_mem_forcing_l O kp sep g av sv).mp ⟨p,gp,force⟩
      · intro hy
        obtain ⟨a,ha,rfl⟩ := (ground_map_full_l M wf A y).mp (sub y hy)
        obtain_dep ⟨d,ad⟩ := total a ha
        have dv := check_ground_val_l M kp sep wf hb gb (show Check_d M b a d from ⟨F,hF,ad⟩)
        obtain_dep ⟨p,gp,force⟩ := (val_mem_forcing_l O kp sep g dv sv).mpr hy
        obtain_dep ⟨q,c⟩ := (kp_pair_l kp).total d p
        have qP := (hP q).mpr ⟨d,(hK d).mpr ⟨a,ha,ad⟩,p,(g.proper p gp).1,c⟩
        exact (val_mem_l M tx).mpr ⟨d,p,⟨q,c,(hT q).mpr ⟨qP,(sat q).mpr ⟨d,p,c,force⟩⟩⟩,gp,dv⟩
    exact ⟨T,tH,eq ▸ tx⟩

/-- 一个名称同时收集旧集合在解释扩张中的全部子集。
    所有候选权表共用实际闭支撑；给定任意子集名，用原子真值在同一权表界内取精确代表。 -/
theorem check_powerset_name_l (kp : M.Models KP) (sep : Sep_schema_d M)
    (power : ∀ X, ∃ P, M.IsPowerSetOf P X) (wf : _root_.WellFounded M.mem)
    {B R z b A : M.Domain} (O : Cond_order_d M B R z) {U : M.Domain → Prop}
    (g : Generic_d M B R z U) (gb : U b) :
    ∃ t W, Val_d M B U t W ∧ ∀ Y : SG_set.{u}, Y ∈ W ↔
      (∃ s, Val_d M B U s Y) ∧ ∀ y, y ∈ Y → y ∈ ground_map_l M wf A := by
  have hb := (g.proper b gb).1
  obtain_dep ⟨H,V,suppV,lower,read⟩ := checked_subset_pool_l kp sep power wf O g gb (A := A)
  obtain_dep ⟨J,hJ⟩ := KP.exists_singleton kp b
  obtain_dep ⟨t,ht⟩ := KP.kprod_exists_l kp H J
  have nt : Name_d M B t := name_adjoin_l M (KP.exists_pair kp) (KP.exists_union kp) suppV (fun p hp => by
    obtain_dep ⟨s,hs,r,hr,c⟩ := (ht p).mp hp
    exact ⟨s,r,c,lower s hs,((hJ r).mp hr).symm ▸ hb⟩)
  obtain_dep ⟨W,w,_⟩ := val_exists_unique_l M wf (ground_setlike_l M) B U nt
  have member Y : Y ∈ W ↔ ∃ s, M.mem s H ∧ Val_d M B U s Y := by
    refine (val_mem_l M w).trans ⟨?_,?_⟩
    · rintro ⟨s,r,⟨p,c,hp⟩,gr,vs⟩
      obtain_dep ⟨s',hs,r',_,c'⟩ := (ht p).mp hp
      exact ⟨s,(kpair_injective_l M c c').1.symm ▸ hs,vs⟩
    · rintro ⟨s,hs,vs⟩
      obtain_dep ⟨p,c⟩ := (kp_pair_l kp).total s b
      exact ⟨s,b,⟨p,c,(ht p).mpr ⟨s,hs,b,(hJ b).mpr rfl,c⟩⟩,gb,vs⟩
  exact ⟨t,W,w,fun Y => (member Y).trans (read Y)⟩


private set_predicate Subset_slice_d / subset_slice_m (B R z b ν L A w p) in M :=
  ⟪∃ i ∈ ν, ∃ x ∈ A, kpair0_sat_l(w,i,x) ∧
    ∃ s, rd_entry0_sat_l(i,s,L) ∧ Named_mem_d(B,R,z,b,s,x,p)⟫

/-- 一张旧序数与旧集合的实际关系表，以各截面枚举全部命名子集。 -/
theorem check_subset_enum_name_l (kp : M.Models KP) (sep : Sep_schema_d M)
    (power : ∀ X, ∃ P, M.IsPowerSetOf P X)
    (enum : ∀ X, ∃ ν L, M.IsOrdinal ν ∧ M.IsSetFunctionFromTo (kp_pair_l kp) L ν X ∧
      M.IsSetSurjectiveOnto (kp_pair_l kp) L ν X)
    (wf : _root_.WellFounded M.mem) {B R z b A : M.Domain} (O : Cond_order_d M B R z)
    {U : M.Domain → Prop} (g : Generic_d M B R z U) (gb : U b) :
    ∃ ν τ S, M.IsOrdinal ν ∧ Val_d M B U τ S ∧
      ∀ Y : SG_set.{u}, (∃ s, Val_d M B U s Y) →
        (∀ y, y ∈ Y → y ∈ ground_map_l M wf A) → ∃ i, M.mem i ν ∧
        ∀ x w, KPair_d M w i x → (ground_map_l M wf w ∈ S ↔ ground_map_l M wf x ∈ Y) := by
  obtain_dep ⟨H,V,supp,low,spec⟩ := checked_subset_pool_l kp sep power wf O g gb (A := A)
  obtain_dep ⟨ν,L,o,fn,onto⟩ := enum H
  obtain_dep ⟨P,hP⟩ := KP.kprod_exists_l kp ν A
  let ρ : Env M 7 := ⟨fun j => [B,R,z,b,ν,L,A].get j,fun _ => b⟩
  let φ : BinarySchema 7 := {
    code := closedₛ subset_slice_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 1) .newest }
  have sat w p : φ.denote ρ w p ↔ ∃ i, M.mem i ν ∧ ∃ x, M.mem x A ∧ KPair_d M w i x ∧
      ∃ s, Rd_entry_d i s L ∧ Named_mem_d B R z b s x p := readₛ subset_slice_sat_l kp.1 ((ρ.push w).push p) ..
  obtain_dep ⟨τ,S,sv,read⟩ := check_subset_name_l kp sep wf (A := P) g gb φ ρ
  let e := ground_map_l M wf
  have ei := ground_map_injective_l M wf kp.1
  refine_pack ⟨ν,τ,S,o,sv,fun Y named sub => ?_⟩
  obtain_dep ⟨s,hs,sy⟩ := (spec Y).mpr ⟨named,sub⟩
  obtain_dep ⟨i,hi,is⟩ := onto s hs
  refine ⟨i,hi,fun x w hw => ⟨?_,?_⟩⟩
  · intro m
    obtain_dep ⟨d,_,⟨p,hp,h⟩,dw⟩ := (read (e w)).mp m
    obtain_dep ⟨j,_,y,_,c,t,jt,hit⟩ := (sat d p).mp h
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M hw ((ei dw) ▸ c)
    exact (named_mem_val_l kp sep wf O g gb sy x).mp ⟨p,hp,fn.1.2 i t s jt is ▸ hit⟩
  · intro m
    obtain_dep ⟨y,hy,ex⟩ := (ground_map_full_l M wf A (e x)).mp (sub (e x) m)
    have hx : M.mem x A := ei ex ▸ hy
    obtain_dep ⟨p,hp,hit⟩ := (named_mem_val_l kp sep wf O g gb sy x).mpr m
    exact (read (e w)).mpr ⟨w,(hP w).mpr ⟨i,hi,x,hx,hw⟩,⟨p,hp,(sat w p).mpr ⟨i,hi,x,hx,hw,s,is,hit⟩⟩,rfl⟩

end YesMetaZFC.Model.Forcing.Internal
