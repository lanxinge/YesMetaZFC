import YesMetaZFC.Model.Forcing.Check.BoundedName

/-! # 弱解释扩张中任意实际名称值的幂集 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel SmallGraph
universe u
variable {M : Structure.{u}}

/-- 整份旧闭支撑内指定的一池名称可以在同一实际滤子下共同求值。 -/
theorem val_name_pool_l (kp : M.Models KP) (wf : _root_.WellFounded M.mem)
    {B b S H : M.Domain} {U : M.Domain → Prop} (bB : M.mem b B) (bu : U b)
    (supp : Supp_d M B S) (sub : M.MemberSubset H S) :
    ∃ t Y, Val_d M B U t Y ∧ ∀ x : SG_set.{u}, x ∈ Y ↔ ∃ s, M.mem s H ∧ Val_d M B U s x := by
  obtain ⟨J,hJ⟩ := KP.exists_singleton kp b
  obtain ⟨t,ht⟩ := KP.kprod_exists_l kp H J
  have name : Name_d M B t := name_adjoin_l M (KP.exists_pair kp) (KP.exists_union kp) supp (fun p hp => by
    obtain_dep ⟨s,hs,r,hr,c⟩ := (ht p).mp hp
    exact ⟨s,r,c,sub s hs,((hJ r).mp hr).symm ▸ bB⟩)
  obtain_dep ⟨Y,hy,_⟩ := val_exists_unique_l M wf (ground_setlike_l M) B U name
  refine ⟨t,Y,hy,fun x => (val_mem_l M hy).trans ⟨?_,?_⟩⟩
  · rintro ⟨s,r,⟨p,c,hp⟩,_,sx⟩
    obtain_dep ⟨s',hs,r',_,c'⟩ := (ht p).mp hp
    exact ⟨s,(kpair_injective_l M c c').1.symm ▸ hs,sx⟩
  · rintro ⟨s,hs,sx⟩
    obtain ⟨p,c⟩ := (kp_pair_l kp).total s b
    exact ⟨s,b,⟨p,c,(ht p).mpr ⟨s,hs,b,(hJ b).mpr rfl,c⟩⟩,bu,sx⟩

private noncomputable def co_named_power_row_s : UnarySchema 4 := {code := closedₛ .existsE (.existsE
  (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
    (mem_force_m (.bound 3) (.bound 4) (.bound 5) .newest (.bound 1) (.bound 6))))}

/-- 用原名称支撑与偏序的积构造候选池，候选权行只允许已经强迫落在目标中的值。 -/
theorem val_powerset_name_l (kp : M.Models KP) (sep : Sep_schema_d M)
    (power : ∀ X, ∃ P, M.IsPowerSetOf P X) (wf : _root_.WellFounded M.mem)
    {B R z b s : M.Domain} (O : Cond_order_d M B R z) {U : M.Domain → Prop}
    (g : Generic_d M B R z U) (bu : U b) {X : SG_set.{u}} (sx : Val_d M B U s X) :
    ∃ t Y, Val_d M B U t Y ∧ ∀ W : SG_set.{u}, W ∈ Y ↔
      (∃ r, Val_d M B U r W) ∧ ∀ x, x ∈ W → x ∈ X := by
  let I := kp_pair_l kp
  let φ := co_named_power_row_s
  let ρ (t : M.Domain) : Env M 4 := ⟨fun i => [B,R,z,t].get i,fun _ => b⟩
  have read t p : φ.denote (ρ t) p ↔ ∃ a r, KPair_d M p a r ∧ Mem_force_d M B R z r a t := by
    simp only [φ,co_named_power_row_s,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l kp.1,mem_force_sat_l M kp.1]
    rfl
  obtain_dep ⟨S,sS,hS⟩ := sx.elim fun _ h => h.1.1
  obtain ⟨P,hP⟩ := KP.kprod_exists_l kp S B
  obtain ⟨A,hA⟩ := sep φ (ρ s) P
  obtain ⟨H,hH⟩ := power A
  have rows {t p} (tH : M.mem t H) (pt : M.mem p t) :
      ∃ a r, M.mem a S ∧ M.mem r B ∧ KPair_d M p a r ∧ Mem_force_d M B R z r a s := by
    obtain ⟨pP,pf⟩ := (hA p).mp ((hH t).mp tH p pt)
    obtain_dep ⟨a,aS,r,rB,c⟩ := (hP p).mp pP
    obtain_dep ⟨a₀,r₀,c',f⟩ := (read s p).mp pf
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M c c'
    exact_pack ⟨a,r,aS,rB,c,f⟩
  obtain ⟨D,hd⟩ := KP.exists_unionOfTwo kp S H
  have closed : Supp_d M B D := by
    intro t td p pt
    rcases (hd t).mp td with tS | tH
    · obtain_dep ⟨a,r,c,aS,rB⟩ := hS t tS p pt
      exact ⟨a,r,c,(hd a).mpr (.inl aS),rB⟩
    · obtain_dep ⟨a,r,aS,rB,c,_⟩ := rows tH pt
      exact ⟨a,r,c,(hd a).mpr (.inl aS),rB⟩
  obtain_dep ⟨t,Y,ty,member⟩ := val_name_pool_l kp wf (g.proper b bu).1 bu closed (fun a ha => (hd a).mpr (.inr ha))
  refine ⟨t,Y,ty,fun W => (member W).trans ⟨?_,?_⟩⟩
  · rintro ⟨w,wH,wW⟩
    refine ⟨⟨w,wW⟩,fun x hx => ?_⟩
    obtain_dep ⟨a,r,⟨p,c,hp⟩,ru,ax⟩ := (val_mem_l M wW).mp hx
    obtain_dep ⟨a',r',_,_,c',f⟩ := rows wH hp
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M c c'
    exact (val_mem_forcing_l O kp sep g ax sx).mp ⟨r,ru,f⟩
  · rintro ⟨⟨w,wW⟩,sub⟩
    obtain ⟨C,cC⟩ := sep φ (ρ w) A
    have cH := (hH C).mpr (fun p hp => ((cC p).mp hp).1)
    obtain_dep ⟨V,cv,_⟩ := val_exists_unique_l M wf (ground_setlike_l M) B U
      (show Name_d M B C from ⟨D,(hd C).mpr (.inr cH),closed⟩)
    have eq : V = W := SG_set.ext fun x => by
      constructor
      · intro hx
        obtain_dep ⟨a,r,⟨p,c,hp⟩,ru,ax⟩ := (val_mem_l M cv).mp hx
        obtain_dep ⟨a',r',c',f⟩ := (read w p).mp ((cC p).mp hp).2
        obtain ⟨rfl,rfl⟩ := kpair_injective_l M c c'
        exact (val_mem_forcing_l O kp sep g ax wW).mp ⟨r,ru,f⟩
      · intro hx
        obtain_dep ⟨a,r,ar,ru,ax⟩ := (val_mem_l M sx).mp (sub x hx)
        have aS := (supp_entry_l M hS sS ar).1
        obtain_dep ⟨p,pu,fa⟩ := (val_mem_forcing_l O kp sep g ax sx).mpr (sub x hx)
        obtain_dep ⟨q,qu,fw⟩ := (val_mem_forcing_l O kp sep g ax wW).mpr hx
        obtain_dep ⟨d,du,dp,dq⟩ := g.directed p q pu qu
        have dB := g.proper d du
        have f₀ := (regular_mem_l O a s).1 p d (g.proper p pu).1 ⟨dB.1,dB.2,dp⟩ fa
        have f₁ := (regular_mem_l O a w).1 q d (g.proper q qu).1 ⟨dB.1,dB.2,dq⟩ fw
        obtain ⟨k,ak⟩ := I.total a d
        have kP := (hP k).mpr ⟨a,aS,d,dB.1,ak⟩
        have kA := (hA k).mpr ⟨kP,(read s k).mpr ⟨a,d,ak,f₀⟩⟩
        have kC := (cC k).mpr ⟨kA,(read w k).mpr ⟨a,d,ak,f₁⟩⟩
        exact (val_mem_l M cv).mpr ⟨a,d,⟨k,ak,kC⟩,du,ax⟩
    exact ⟨C,cH,eq ▸ cv⟩

end YesMetaZFC.Model.Forcing.Internal
