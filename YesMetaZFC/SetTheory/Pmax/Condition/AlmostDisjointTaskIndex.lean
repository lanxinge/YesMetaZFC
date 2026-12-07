import YesMetaZFC.SetTheory.Pmax.Condition.ConditionUniform
import YesMetaZFC.SetTheory.Ord.Code.Admissible
import YesMetaZFC.SetTheory.Ord.Code.Natural
import YesMetaZFC.SetTheory.InnerModel.Recursion.FunctionGraph

/-! # 原条件中稠密任务的实际序数编号 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {L : Structure.{v}}

set_predicate Co_pair_count0_d / co_pair_count0_m (t w X U f C H i n) in L :=
  ⟪∃ p ∈ X, ∃ a ∈ t, ∃ b ∈ t, ∃ c ∈ w, ∃ d ∈ w, ∃ q ∈ U,
    kpair0_sat_l(p,a,b) ∧ rd_entry0_sat_l(p,i,H) ∧ rd_entry0_sat_l(a,c,f) ∧ rd_entry0_sat_l(b,d,f) ∧
    kpair0_sat_l(q,c,d) ∧ rd_entry0_sat_l(q,n,C)⟫

theorem co_pair_count0_delta_l {m} (t w X U f C H i n : Term m) :
    (co_pair_count0_m t w X U f C H i n).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
    .conj (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..)))))

/-- 沿原方块双射回读坐标，把各坐标的实际计数送到自然数配对图。 -/
theorem co_pair_count_l (k : L.Models KP) {t ω X U f C H η : L.Domain}
    (grid : Oc_grid_d t X) (natgrid : Oc_grid_d ω U)
    (table : L.IsSetInjectionFromTo (kp_pair_l k) C U ω)
    (count : L.IsSetInjectionFromTo (kp_pair_l k) f t ω)
    (order : L.IsSetBijectionFromTo (kp_pair_l k) H X η) :
    L.CardinalLessOrEqual (kp_pair_l k) η ω := by
  let I := kp_pair_l k
  let φ : Delta0BinarySchema 7 := {
    code := closedₛ co_pair_count0_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 1) .newest
    delta0 := deltaₛ co_pair_count0_delta_l .. }
  let ψ := S1_binary.of_delta0 φ
  let ρ : Env L 7 := ⟨fun i => [t,ω,X,U,f,C,H].get i,fun _ => t⟩
  have read i n : ψ.schema.denote ρ i n ↔ Co_pair_count0_d t ω X U f C H i n :=
    (S1_binary.of_delta0_sat_l φ ρ i n).trans (readₛ co_pair_count0_sat_l (hE := k.1) ..)
  have total i (iη : L.mem i η) : ∃ n, ψ.schema.denote ρ i n := by
    obtain_dep ⟨p,pX,pi⟩ := order.2 i iη
    obtain_dep ⟨a,aT,b,bt,tag⟩ := grid.1 p pX
    obtain_dep ⟨c,cw,ac⟩ := count.1.2.2 a aT
    obtain_dep ⟨d,dw,bd⟩ := count.1.2.2 b bt
    obtain_dep ⟨q,qU,pair⟩ := natgrid.2 c cw d dw
    obtain_dep ⟨n,_,qn⟩ := table.1.2.2 q qU
    exact ⟨n,(read i n).mpr ⟨p,pX,a,aT,b,bt,c,cw,d,dw,q,qU,tag,pi,ac,bd,pair,qn⟩⟩
  have unique i (_ : L.mem i η) n m (in' : ψ.schema.denote ρ i n) (im : ψ.schema.denote ρ i m) : n = m := by
    obtain_dep ⟨p,_,a,_,b,_,c,_,d,_,q,_,tag,pi,ac,bd,pair,qn⟩ := (read i n).mp in'
    obtain_dep ⟨p',_,a',_,b',_,c',_,d',_,q',_,tag',pi',ac',bd',pair',qm⟩ := (read i m).mp im
    have pe := order.1.2 p p' i pi pi'
    subst p'
    obtain ⟨rfl,rfl⟩ := I.injective tag tag'
    have ce := count.1.1.2 a c c' ac ac'
    have de := count.1.1.2 b d d' bd bd'
    subst c' d'
    have qe := I.unique pair pair'
    subst q'
    exact table.1.1.2 q n m qn qm
  obtain_dep ⟨J,fn,edge⟩ := s1_function_l k ψ ρ η ω total unique (fun i _ n h => by
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,qn⟩ := (read i n).mp h
    exact table.1.output_mem_of_pairMember qn)
  refine ⟨J,fn0_function_l k fn,?_⟩
  intro i j n in' jn
  obtain_dep ⟨p,_,a,_,b,_,c,_,d,_,q,_,tag,pi,ac,bd,pair,qn⟩ := (read i n).mp ((edge i n).mp in').2
  obtain_dep ⟨p',_,a',_,b',_,c',_,d',_,q',_,tag',pj,ac',bd',pair',qn'⟩ := (read j n).mp ((edge j n).mp jn).2
  have qe := table.2 q q' n qn qn'
  subst q'
  obtain ⟨rfl,rfl⟩ := I.injective pair pair'
  have ae := count.2 a a' c ac ac'
  have be := count.2 b b' d bd bd'
  subst a' b'
  have pe := I.unique tag tag'
  subst p'
  exact order.1.1.1.2 p i j pi pj

/-- 传递弱源中的自然数方块带有实际的自然数单射编号。 -/
theorem co_ad_nat_index_l (Z : M.Models ZF) (K : L.Models KP) (sep : Sep_schema_d L)
    (e : L.Domain → M.Domain) (ei : Function.Injective e)
    (ef : ∀ a v, M.mem v (e a) ↔ ∃ b, L.mem b a ∧ e b = v)
    {ω : L.Domain} (hw : L.IsOmega ω) (mw : M.IsOmega (e ω)) :
    ∃ X C, Oc_grid_d ω X ∧ L.IsSetInjectionFromTo (kp_pair_l K) C X ω := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨U,δ,N,nat,ng⟩ := oc_admissible_square_l Z K sep e ei ef (hw.isOrdinal K)
  have nδ : L.MemberSubset δ ω := by
    intro n hn
    obtain_dep ⟨p,pU,pn⟩ := ng.2 n hn
    obtain_dep ⟨a,aw,b,bw,pab⟩ := nat.2.1.1 p pU
    have nat' := (oc_square_image_l e ei ef K k).mp nat
    have im {a b} (h : L.mem a b) := (image_member_l e ei ef).mpr h
    have code := ((nat'.codes_l Z ..).mpr ⟨e p,im pU,image_kpair_l e ef pab,
      (image_entry_iff_l e ei ef (KP.exists_pair K) k.1 p n N).mp pn⟩).1
    exact (image_member_l e ei ef).mp (oc_pair_natural_l (kp_pair_l k) Z mw (im aw) (im bw) code)
  exact ⟨U,N,nat.2.1,fn0_function_l K (nat.2.2.2.1.mono_target_l nδ),ng.1.2⟩

/-- 临界序数的整个典范配对图在条件内。每个条目落在较小方块中，
    较小方块的实际序型由原计数图注入自然数，故其序型低于临界序数。 -/
theorem co_ad_task_square_l (Z : M.Models ZF) (K : L.Models KP) (sep : Sep_schema_d L)
    (e : L.Domain → M.Domain) (ei : Function.Injective e)
    (ef : ∀ a v, M.mem v (e a) ↔ ∃ b, L.mem b a ∧ e b = v)
    {ω κ : L.Domain} (hw : L.IsOmega ω) (mw : M.IsOmega (e ω))
    (height : L.IsHartogsNumber (kp_pair_l K) κ ω) :
    ∃ X η F, Oc_square_d κ X η F ∧ L.MemberSubset η κ ∧
      L.IsSetBijectionFromTo (kp_pair_l K) F X η := by
  let k := ZF.modelsKP Z
  have lim := co_hartogs_omega_limit_l K hw height
  obtain_dep ⟨U,N,nat,nt⟩ := co_ad_nat_index_l Z K sep e ei ef hw mw
  have up {t X η F : L.Domain} (h : Oc_square_d t X η F) := (oc_square_image_l e ei ef K k).mp h
  have im {a b} (h : L.mem a b) := (image_member_l e ei ef).mpr h
  have read {t X η F p a b d : L.Domain} (h : Oc_square_d t X η F) (pX : L.mem p X)
      (pab : KPair_d L p a b) (pd : Rd_entry_d p d F) :
      Oc_pair_d (kp_pair_l k) (e a) (e b) (e d) :=
    (((up h).codes_l Z ..).mpr ⟨e p,im pX,image_kpair_l e ef pab,
      (image_entry_iff_l e ei ef (KP.exists_pair K) k.1 p d F).mp pd⟩).1
  obtain_dep ⟨X,η,F,sq,f⟩ := oc_admissible_square_l Z K sep e ei ef height.1
  have bounded : L.MemberSubset η κ := by
    intro d hd
    obtain_dep ⟨p,pX,pd⟩ := f.2 d hd
    obtain_dep ⟨a,aκ,b,bκ,pab⟩ := sq.2.1.1 p pX
    obtain_dep ⟨t,tκ,aT,bt⟩ : ∃ t, L.mem t κ ∧ L.mem a t ∧ L.mem b t := by
      rcases height.1.wellOrder.linear.compare a aκ b bκ with eq | ab | ba
      · obtain_dep ⟨t,tκ,bt⟩ := lim.2.2 b bκ
        exact ⟨t,tκ,(K.1.eq_of_same_members a b eq).symm ▸ bt,bt⟩
      · obtain_dep ⟨t,tκ,bt⟩ := lim.2.2 b bκ
        exact ⟨t,tκ,(height.1.mem tκ).transitive b bt a ab,bt⟩
      · obtain_dep ⟨t,tκ,aT⟩ := lim.2.2 a aκ
        exact ⟨t,tκ,aT,(height.1.mem tκ).transitive a aT b ba⟩
    have ot := height.1.mem tκ
    obtain_dep ⟨Y,τ,H,small,bj⟩ := oc_admissible_square_l Z K sep e ei ef ot
    obtain_dep ⟨u,uY,tag⟩ := small.2.1.2 a aT b bt
    obtain_dep ⟨d',d'τ,ud'⟩ := bj.1.1.2.2 u uY
    obtain_dep ⟨g,gt⟩ := (height.2 t ot).mp tκ
    have τκ := (height.2 τ small.2.2.1).mpr (co_pair_count_l K small.2.1 nat nt gt bj)
    have eq := ei (oc_pair_unique_l (kp_pair_l k) Z (read sq pX pab pd) (read small uY tag ud'))
    exact eq.symm ▸ height.1.transitive τ τκ d' d'τ
  exact_pack ⟨X,η,F,sq,bounded,f⟩

/-- 典范方块的临界序数界给出原任务编号。 -/
theorem co_ad_task_index_l (Z : M.Models ZF) (K : L.Models KP) (sep : Sep_schema_d L)
    (e : L.Domain → M.Domain) (ei : Function.Injective e)
    (ef : ∀ a v, M.mem v (e a) ↔ ∃ b, L.mem b a ∧ e b = v)
    {ω κ : L.Domain} (hw : L.IsOmega ω) (mw : M.IsOmega (e ω))
    (height : L.IsHartogsNumber (kp_pair_l K) κ ω) :
    ∃ X C, Oc_grid_d κ X ∧ L.IsSetInjectionFromTo (kp_pair_l K) C X κ := by
  obtain_dep ⟨X,_,F,sq,bounded,f⟩ := co_ad_task_square_l Z K sep e ei ef hw mw height
  exact ⟨X,F,sq.2.1,fn0_function_l K (sq.2.2.2.1.mono_target_l bounded),f.1.2⟩

end YesMetaZFC.SetTheory.Pmax
