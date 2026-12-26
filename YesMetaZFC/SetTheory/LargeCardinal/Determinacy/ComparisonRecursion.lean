import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.ComparisonGame
import YesMetaZFC.SetTheory.Descriptive.Game.Contraction
import YesMetaZFC.SetTheory.Descriptive.Scale.Semiscale
import YesMetaZFC.SetTheory.CollectionChoice
open scoped YesMetaZFC.Tactic.Slim

/-! # 由比较应答构造 Martin–Monk 递缩方程

状态是 (当前集合，剩余实数)。先固定每个集合的后继和两张应答图，
再由剩余实数的第一位选择应答。后继集合始终与这一位无关。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Mm_output_d / mm_output_m (V X z y) in M :=
  ⟪∃ p, KPair_d(p,X,z) ∧ Rd_entry_d(p,y,V)⟫

structure Mm_solution_d (ω B D o V : M.Domain) : Prop where
  total : ∀ X z, M.mem X D → M.mem z B → ∃ y, M.mem y B ∧ Mm_output_d V X z y
  typed : ∀ X z y, Mm_output_d V X z y → M.mem y B
  unique : ∀ X z y y', Mm_output_d V X z y → Mm_output_d V X z y' → y = y'
  step : ∀ X, M.mem X D → ∃ Y f g, M.mem Y D ∧ Mm_gain_d false ω B X Y f ∧ Mm_gain_d true ω B X Y g ∧
    ∀ z t i y v, M.mem z B → M.mem t B → Cons_d I o i t z →
      Mm_output_d V X z y → Mm_output_d V Y t v →
      (i = o → Rd_entry_d v y f) ∧ (i ≠ o → Rd_entry_d v y g)

private set_predicate Mm_select_d / mm_select_m (ω B D X c) in M :=
  ⟪∃ Y ∈ D, ∃ f g, rd_triple0_sat_l(c,Y,f,g) ∧ Mm_gain_d[false] (ω,B,X,Y,f) ∧ Mm_gain_d[true] (ω,B,X,Y,g)⟫

private set_predicate Mm_move_d / mm_move_m (B o K p c) in M using I, Z.1 :=
  ⟪∃ X z d Y f g t i q h, KPair_d(p,X,z) ∧ Rd_entry_d(X,d,K) ∧ rd_triple0_sat_l(d,Y,f,g) ∧
    t ∈ B ∧ Cons_d(o,i,t,z) ∧ KPair_d(q,Y,t) ∧ KPair_d(c,q,h) ∧
    ((Formula.satisfies_extensionalEq_iff_eq(i,o) ∧ Formula.satisfies_extensionalEq_iff_eq(h,f)) ∨
     (¬ Formula.satisfies_extensionalEq_iff_eq(i,o)) ∧ Formula.satisfies_extensionalEq_iff_eq(h,g))⟫

variable {ω B D o : M.Domain}

theoremₛ mm_solution_l (base : Baire_d I ω B) (empty : ∀ x, ¬ M.mem x o)
    (next : ∀ X, M.mem X D → ∃ Y f g, M.mem Y D ∧ Mm_gain_d false ω B X Y f ∧ Mm_gain_d true ω B X Y g) :
    ∃ V, Mm_solution_d CM ω B D o V := by
  classical
  let k := ZF.modelsKP Z
  let ρ : Env M 3 := ⟨[ω,B,D].get,fun _ => ω⟩
  let φ : BinarySchema 3 := {code := closedₛ set! (c X ω B D) ⟪⌜mm_select_m⌝ₚ(ω,B,D,X,c)⟫}
  have select X c : φ.denote ρ X c ↔ Mm_select_d ω B D X c := readₛ mm_select_sat_l Z.1 ..
  obtain ⟨U,K,fk,law⟩ := ZFC.collect_choice_l I CM φ ρ D (by
    intro X xd
    obtain ⟨Y,f,g,yd,ff,fg⟩ := next X xd
    obtain ⟨p,fp⟩ := (I).total f g
    obtain ⟨c,yc⟩ := (I).total Y p
    exact ⟨c,(select _ _).mpr ⟨Y,yd,f,g,⟨p,fp,yc⟩,ff,fg⟩⟩)
  obtainₛ S,prod := ⟪D × B⟫ using I
  let η : Env M 3 := ⟨[B,o,K].get,fun _ => o⟩
  let ψ : BinarySchema 3 := {code := closedₛ set! (c p B o K) ⟪⌜mm_move_m⌝ₚ(B,o,K,p,c)⟫}
  have move p c : ψ.denote η p c ↔ Mm_move_d CM B o K p c := readₛ mm_move_sat_l CM ..
  obtain ⟨A,J,fj,read⟩ := ZFC.collect_choice_l I CM ψ η S (by
    intro p hp
    obtain ⟨X,xd,z,hz,px⟩ := (prod p).mp hp
    obtain ⟨d,_,xd'⟩ := fk.2.2 X xd
    obtain ⟨Y,_,f,g,code,_⟩ := (select _ _).mp (law _ _ xd')
    obtain ⟨i,t,_,ft,cons⟩ := tail_omega_l I Z base.1 empty ((base.2 _).mp hz)
    obtain ⟨q,qy⟩ := (I).total Y t
    obtain ⟨c,cp⟩ := (I).total q (if i = o then f else g)
    refine ⟨c,(move _ _).mpr ⟨X,z,d,Y,f,g,t,i,q,_,px,xd',code,(base.2 _).mpr ft,cons,qy,cp,?_⟩⟩
    split
    · exact .inl ⟨by assumption,rfl⟩
    · exact .inr ⟨by assumption,rfl⟩)
  have sys : Mm_system_d Z ω B S J := by
    refine ⟨fj.1,fun p hp => ?_⟩
    obtain ⟨c,_,pc⟩ := fj.2.2 _ hp
    obtain ⟨X,z,d,Y,f,g,t,i,q,h,_,xd,code,tb,_,qy,ch,side⟩ := (move _ _).mp (read _ _ pc)
    obtain ⟨Y',yd,f',g',code',ff,fg⟩ := (select _ _).mp (law _ _ xd)
    obtain ⟨rfl,rfl,rfl⟩ := code'.unique_l code
    refine ⟨q,h,(prod q).mpr ⟨_,yd,t,tb,qy⟩,?_,?_,c,pc,ch⟩
    · exact side.elim (fun e => e.2.symm ▸ ff.1) (fun e => e.2.symm ▸ fg.1)
    · exact side.elim (fun e => e.2.symm ▸ ff.2.1) (fun e => e.2.symm ▸ fg.2.1)
  obtain ⟨V,fv,update⟩ := sys.solve_l Z base (ZFC.dc_l I CM base.1)
  refine ⟨V,⟨?_,?_,?_,?_⟩⟩
  · intro X z xd zb
    obtain ⟨p,px⟩ := (I).total X z
    obtain ⟨y,hy,py⟩ := fv.2.1 p ((prod _).mpr ⟨_,xd,_,zb,px⟩)
    exact ⟨y,hy,p,px,py⟩
  · rintro _ _ _ ⟨_,_,py⟩
    exact (fv.bound_l py).2
  · rintro _ _ _ _ ⟨p,px,py⟩ ⟨q,qx,qy⟩
    obtain rfl := kpair_unique_l M Z.1 px qx
    exact (fn0_function_l k fv).1.2 _ _ _ py qy
  intro X xd
  obtain ⟨d,_,xd'⟩ := fk.2.2 X xd
  obtain ⟨Y,yd,f,g,code,ff,fg⟩ := (select _ _).mp (law _ _ xd')
  refine ⟨Y,f,g,yd,ff,fg,?_⟩
  rintro z t i y v zb tb cons ⟨p,px,py⟩ ⟨q,qy,qv⟩
  obtain ⟨c,_,pc⟩ := fj.2.2 p (fv.bound_l py).1
  obtain ⟨X',z',d',Y',f',g',t',i',q',h,px',xd₀,code',tb',cons',qy',ch,side⟩ :=
    (move _ _).mp (read _ _ pc)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M px' px
  obtain rfl := fk.1.2 _ _ _ xd₀ xd'
  obtain ⟨rfl,rfl,rfl⟩ := code'.unique_l code
  obtain ⟨rfl,rfl⟩ := cons_real_injective_l Z base empty tb' tb zb cons' cons
  obtain rfl := kpair_unique_l M Z.1 qy' qy
  have vy := update _ _ _ _ _ ⟨_,pc,ch⟩ qv py
  rcases side with ⟨h,rfl⟩ | ⟨h,rfl⟩
  · exact ⟨fun _ => vy,fun n => (n h).elim⟩
  · exact ⟨fun e => (h e).elim,fun _ => vy⟩

end YesMetaZFC.SetTheory.LargeCardinal
