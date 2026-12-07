import YesMetaZFC.SetTheory.Pmax.Iteration.AuxiliaryReferences
import YesMetaZFC.SetTheory.Ideal.WeakRank
import YesMetaZFC.SetTheory.Collapse.RelationLeastDescent
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut

/-! # 旧载体上的真实外部失败在辅助扩张内已有下降图 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Ideal Model.Forcing Model.Forcing.Internal Model.SmallGraph
universe u
variable {M : Structure.{u}}

/-- 对旧集合上的实际边图，内部良基产生真实序数秩。若外部不良基，取内部无极小元子集，
    在旧矩形的实际扩张幂集中生成下降图。扩张不需要完整替换或依赖选择。 -/
theorem il_aux_descent_l (kp : M.Models KP) (sep : Sep_schema_d M)
    (power : ∀ A, ∃ P, M.IsPowerSetOf P A)
    (enum : ∀ A, ∃ ν L, M.IsOrdinal ν ∧ M.IsSetFunctionFromTo (kp_pair_l kp) L ν A ∧
      M.IsSetSurjectiveOnto (kp_pair_l kp) L ν A)
    (wf : _root_.WellFounded M.mem) {ω C B R b : M.Domain} (hw : M.IsOmega ω)
    (O : Cond_order_d M B R B) {U : M.Domain → Prop} (g : Generic_d M B R B U) (gb : U b) :
    let E := ext_structure_l (il_weak_names_l kp wf B) U
    ∀ (e : M.Domain → E.Domain), (∀ a, (e a).val = ground_map_l M wf a) →
      (∀ a x, E.mem x (e a) ↔ ∃ y, M.mem y a ∧ e y = x) → ∀ S : E.Domain,
      (¬ _root_.WellFounded (fun x y : {x : E.Domain // E.mem x (e C)} => Rd_entry_d x.val y.val S)) ↔
        ∃ f : E.Domain, Fn0_d (e ω) (e C) f ∧ Wf_desc_d S f := by
  let Q := il_weak_names_l kp wf B
  let E := ext_structure_l Q U
  dsimp only
  intro e emap full S
  let r (x y : {x : E.Domain // E.mem x (e C)}) := Rd_entry_d x.val y.val S
  have empty : ∃ t, Name_d M B t := by
    obtain_dep ⟨z,hz⟩ := KP.exists_empty kp
    exact ⟨z,name_empty_l M (KP.exists_pair kp) B z hz⟩
  have ext := ext_extensional_l Q U
  have pair := val_pair_l kp wf (ground_setlike_l M) empty g
  have union := val_union_l kp sep wf (ground_setlike_l M) empty g
  have sepE : Sep_schema_d E := val_separation_l kp sep wf (ground_setlike_l M) empty O g
  have ei : Function.Injective e := fun a b h => ground_map_injective_l M wf kp.1
    ((emap a).symm.trans ((congrArg (fun x : E.Domain => x.val) h).trans (emap b)))
  have mem {a b} : E.mem (e a) (e b) ↔ M.mem a b := image_member_l e ei full
  have ordinal {a} (h : M.IsOrdinal a) : E.IsOrdinal (e a) :=
    image_ordinal_l e ei full kp.1 (ext_foundation_l Q U) h
  have ωE := il_aux_omega_image_l kp wf ext e ei full hw
  have insert (a p : E.Domain) : ∃ A, ∀ x, E.mem x A ↔ E.mem x a ∨ x = p := by
    obtain_dep ⟨s,hs⟩ := pair p p
    obtain_dep ⟨w,hw⟩ := pair a s
    obtain_dep ⟨A,hA⟩ := union w
    refine ⟨A,fun x => (hA x).trans ⟨?_,?_⟩⟩
    · rintro ⟨y,hy,hx⟩
      rcases (hw y).mp hy with rfl | rfl
      · exact .inl hx
      · exact .inr (((hs x).mp hx).elim id id)
    · rintro (hx | rfl)
      · exact ⟨a,(hw a).mpr (.inl rfl),hx⟩
      · exact ⟨s,(hw s).mpr (.inr rfl),(hs _).mpr (.inl rfl)⟩
  constructor
  · intro bad
    have notrel : ¬ Wf_rel_d (e C) S := by
      intro well
      obtain_dep ⟨α,F,_,rank,down⟩ := il_weak_rank_l kp sep power enum wf O g gb e emap full well
      have acc (a : E.Domain) : ∀ x : {x : E.Domain // E.mem x (e C)}, Rd_entry_d x.val a F → Acc r x := by
        induction a using (ext_wf_l Q U).induction with
        | h a ih =>
          intro x xa
          refine .intro x fun y yx => ?_
          obtain_dep ⟨b,_,yb⟩ := rank.2.1 y.val y.property
          exact ih b (down b a y.val x.val yb xa yx) y yb
      exact bad ⟨fun x => by
        obtain_dep ⟨a,_,xa⟩ := rank.2.1 x.val x.property
        exact acc a x xa⟩
    have badSet : ∃ Y, E.MemberSubset Y (e C) ∧ (∃ a, E.mem a Y) ∧
        ∀ x, E.mem x Y → ∃ y, E.mem y Y ∧ Rd_entry_d y x S := by
      classical
      apply Classical.byContradiction
      intro no
      apply notrel
      intro Y sub ne
      apply Classical.byContradiction
      intro none
      apply no
      refine ⟨Y,sub,ne,fun x hx => ?_⟩
      exact Classical.byContradiction (fun h => none ⟨x,hx,fun y hy edge => h ⟨y,hy,edge⟩⟩)
    obtain_dep ⟨Y,sub,⟨a,ha⟩,down⟩ := badSet
    obtain_dep ⟨ν,L,on,fn,onto⟩ := enum C
    let η : Env M 3 := ⟨fun i => [ν,C,L].get i,fun _ => ν⟩
    have fnE : Fn0_d (e ν) (e C) (e L) := (fn0_sat_l ext (image_env_l e η) ..).mp
      ((delta0_image_l e ei full (fn0_delta_l (.bound (0 : Fin 3)) (.bound 1) (.bound 2)) η).mp
        ((fn0_sat_l kp.1 η ..).mpr (fn0_of_function_l kp fn)))
    have entry i j R := image_entry_iff_l e ei full (KP.exists_pair kp) ext i j R
    have ontoE x (hx : E.mem x (e C)) : ∃ i, E.mem i (e ν) ∧ Rd_entry_d i x (e L) := by
      obtain ⟨y,hy,rfl⟩ := (full C x).mp hx
      obtain_dep ⟨i,hi,iy⟩ := onto y hy
      exact ⟨e i,mem.mpr hi,(entry i y L).mp iy⟩
    obtain_dep ⟨z,zero,zw⟩ := hw.1.1
    have oz : ∀ x, ¬ E.mem x (e z) := fun x h => ((full z x).mp h).elim fun a ha => zero a ha.1
    have pred x (hx : E.mem x (e ω)) : x = e z ∨ ∃ i, E.mem i (e ω) ∧ E.SuccessorOf x i := by
      obtain ⟨n,nw,rfl⟩ := (full ω x).mp hx
      rcases SetTheory.Internal.omega_cases_l kp hw nw with o | ⟨i,iw,s⟩
      · exact .inl (congrArg e (kp.1.eq_of_same_members n z (fun x => iff_of_false (o x) (zero x))))
      · exact .inr ⟨e i,mem.mpr iw,image_successor_l (hEN := ext) e ei full kp.1 s⟩
    let φ : Delta0BinarySchema 0 := {code := .mem 1 0,delta0 := .mem ..}
    obtain_dep ⟨W,hW⟩ := rw_rel_exists_l kp φ ⟨Fin.elim0,fun _ => ω⟩ ω
    have ord i j : Rd_entry_d i j (e W) ↔ E.mem i (e ω) ∧ E.mem j (e ω) ∧ E.mem i j := by
      constructor
      · intro h
        obtain_dep ⟨x,y,xy,rfl,rfl⟩ := (image_entries_l e full (fun p hp => by
          obtain_dep ⟨x,_,y,_,c,_⟩ := (hW p).mp hp
          exact ⟨x,y,c⟩) i j).mp h
        have h := (hW.entry_l kp).mp xy
        exact ⟨mem.mpr h.1,mem.mpr h.2.1,mem.mpr h.2.2⟩
      · rintro ⟨iw,jw,ij⟩
        obtain ⟨x,xw,rfl⟩ := (full ω i).mp iw
        obtain ⟨y,yw,rfl⟩ := (full ω j).mp jw
        exact (entry x y W).mp ((hW.entry_l kp).mpr ⟨xw,yw,mem.mp ij⟩)
    obtain_dep ⟨P,hP⟩ := KP.kprod_exists_l kp ω C
    have prod := image_product_l (hEM := kp.1) (hPM := KP.exists_pair kp) (hEN := ext) (hPN := pair) e ei full hP
    obtain_dep ⟨P',H,eq,pow⟩ := il_weak_ground_power_l kp sep power wf O g gb P
    have same : P' = e P := Subtype.ext (eq.trans (emap P).symm)
    obtain_dep ⟨f,ff,next⟩ := wf_least_descent_l ext sepE pair union insert (ordinal (hw.isOrdinal kp)) oz pred ord
      (ordinal on) fnE ontoE prod (same ▸ pow) sub ha down
    exact ⟨f,ff.mono_target_l sub,next⟩
  · rintro ⟨f,ff,next⟩ h
    have well : Wf_rel_d (e C) S := by
      intro A low ne
      obtain_dep ⟨x,xA⟩ := ne
      have min (x : {x : E.Domain // E.mem x (e C)}) (hx : E.mem x.val A) :
          ∃ a, E.mem a A ∧ ∀ y, E.mem y A → ¬ Rd_entry_d y a S := by
        induction x using h.induction with
        | h x ih =>
          classical
          by_cases t : ∃ y, E.mem y A ∧ Rd_entry_d y x.val S
          · obtain_dep ⟨y,hy,edge⟩ := t
            exact ih ⟨y,low y hy⟩ edge hy
          · exact ⟨x.val,hx,fun y hy edge => t ⟨y,hy,edge⟩⟩
      exact min ⟨x,low x xA⟩ xA
    exact wf_no_desc_sep_l ext sepE ωE well ff next

/-- 在共同的旧载体上，外层有实际下降列时弱辅助扩张已有自己的下降列。
    两侧必用同一边图及其成员满像。 -/
theorem il_aux_descent_absolute_l {F : Structure.{v}} (extF : Extensional F)
    (kp : M.Models KP) (sep : Sep_schema_d M)
    (power : ∀ A, ∃ P, M.IsPowerSetOf P A)
    (enum : ∀ A, ∃ ν L, M.IsOrdinal ν ∧ M.IsSetFunctionFromTo (kp_pair_l kp) L ν A ∧
      M.IsSetSurjectiveOnto (kp_pair_l kp) L ν A)
    (wf : _root_.WellFounded M.mem) {ω C B R b : M.Domain} (hw : M.IsOmega ω)
    (O : Cond_order_d M B R B) {U : M.Domain → Prop} (g : Generic_d M B R B U) (gb : U b) :
    let E := ext_structure_l (il_weak_names_l kp wf B) U
    ∀ (e : M.Domain → E.Domain), (∀ a, (e a).val = ground_map_l M wf a) →
      (∀ a x, E.mem x (e a) ↔ ∃ y, M.mem y a ∧ e y = x) →
    ∀ (k : E.Domain → F.Domain), Function.Injective k →
      (∀ a x, F.mem x (k a) ↔ ∃ y, E.mem y a ∧ k y = x) → F.IsOmega (k (e ω)) →
    ∀ S : E.Domain,
      (∃ f : E.Domain, Fn0_d (e ω) (e C) f ∧ Wf_desc_d S f) ↔
      ∃ f : F.Domain, Fn0_d (k (e ω)) (k (e C)) f ∧ Wf_desc_d (k S) f := by
  let Q := il_weak_names_l kp wf B
  let E := ext_structure_l Q U
  dsimp only
  intro e emap full k ki kf ωF S
  have ext := ext_extensional_l Q U
  have entry (i x f : E.Domain) : Rd_entry_d i x f ↔ Rd_entry_d (k i) (k x) (k f) := by
    let ρ : Env E 3 := ⟨fun j => [i,x,f].get j,fun _ => f⟩
    let φ := rd_entry0_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2)
    exact (rd_entry0_sat_l ext ρ ..).symm.trans
      ((delta0_image_l k ki kf (rd_entry0_delta_l ..) ρ (φ := φ)).trans (rd_entry0_sat_l extF (image_env_l k ρ) ..))
  have succ (i j : E.Domain) : E.SuccessorOf j i ↔ F.SuccessorOf (k j) (k i) := by
    let ρ : Env E 2 := ⟨Fin.cases j (fun _ => i),fun _ => i⟩
    exact (KP.succ0_sat_l ext ρ (.bound 0) (.bound 1)).symm.trans
      ((delta0_image_l k ki kf (KP.succ0_delta_l ..) ρ).trans (KP.succ0_sat_l extF (image_env_l k ρ) (.bound 0) (.bound 1)))
  constructor
  · rintro ⟨f,fn,down⟩
    let ρ : Env E 3 := ⟨fun i => [e ω,e C,f].get i,fun _ => f⟩
    have ff : Fn0_d (k (e ω)) (k (e C)) (k f) := (fn0_sat_l extF (image_env_l k ρ) ..).mp
      ((delta0_image_l k ki kf (fn0_delta_l (.bound (0 : Fin 3)) (.bound 1) (.bound 2)) ρ).mp
        ((fn0_sat_l ext ρ ..).mpr fn))
    refine ⟨k f,ff,fun i j x y s ix jy => ?_⟩
    obtain ⟨i,_,rfl⟩ := (kf (e ω) i).mp (ff.bound_l ix).1
    obtain ⟨j,_,rfl⟩ := (kf (e ω) j).mp (ff.bound_l jy).1
    obtain ⟨x,_,rfl⟩ := (kf (e C) x).mp (ff.bound_l ix).2
    obtain ⟨y,_,rfl⟩ := (kf (e C) y).mp (ff.bound_l jy).2
    exact (entry y x S).mp (down i j x y ((succ i j).mpr s) ((entry i x f).mpr ix) ((entry j y f).mpr jy))
  · rintro ⟨f,fn,down⟩
    apply (il_aux_descent_l kp sep power enum wf hw O g gb e emap full S).mp
    intro well
    have none (x : {x : E.Domain // E.mem x (e C)}) :
        ∀ i, F.mem i (k (e ω)) → ¬ Rd_entry_d i (k x.val) f := by
      induction x using well.induction with
      | h x ih =>
        intro i iw ix
        obtain_dep ⟨j,jis,jw⟩ := ωF.1.2 i iw
        obtain_dep ⟨z,zC,jz⟩ := fn.2.1 j jw
        obtain ⟨y,yC,rfl⟩ := (kf (e C) z).mp zC
        exact ih ⟨y,yC⟩ ((entry y x.val S).mpr (down i j (k x.val) (k y) jis ix jz)) j jw jz
    obtain_dep ⟨i,_,iw⟩ := ωF.1.1
    obtain_dep ⟨z,zC,iz⟩ := fn.2.1 i iw
    obtain ⟨x,xC,rfl⟩ := (kf (e C) z).mp zC
    exact none ⟨x,xC⟩ i iw iz

end YesMetaZFC.SetTheory.Pmax
