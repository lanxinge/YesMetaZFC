import YesMetaZFC.SetTheory.Pmax.Hull.BranchSyntax
import YesMetaZFC.Model.SetTheory.TransfiniteChoice
import YesMetaZFC.SetTheory.KP.Natural

/-! # 在 KP 中从类树分支取得实际超限依赖递归和有界指标收集 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (K : M.Models KP)
local_alias "I" => kp_pair_l K

variable {n : Nat} (φ : BinarySchema n) in
private set_predicate Cl_recursion_node_d / cl_recursion_node_m (e:assign[n] Ω F) in M using I,φ :=
  ⟪∃ i ∈ Ω, Formula.satisfies_isSequenceOfLength_iff(F,i) ∧ ∀ t ∈ i, Tc_row_ok_d(e,F,t)⟫

private set_predicate Cl_recursion_domain_d / cl_recursion_domain_m (Y F t) in M using (Extensional M) :=
  ⟪∃ a ∈ Y, rd_entry0_sat_l(t,a,F)⟫

/-- 有界高度的类树分支模式足以执行依赖整个旧前缀的可定义递归。
    分支是模型内集合，其并给出递归图。用实际值域将定义域的检验限制为有界公式。 -/
theorem cl_branch_recursive_l {n : Nat} {Ω : M.Domain}
    (lim : M.IsLimitOrdinal Ω) (branch : Mb_branch_schema_d M Ω)
    (φ : BinarySchema n) (ρ : Env M n)
    (step : ∀ i F, M.mem i Ω → M.IsRecursiveSequence I (φ.denote ρ) F i → ∃ y, φ.denote ρ F y) :
    ∃ F, M.IsRecursiveSequence I (φ.denote ρ) F Ω := by
  let η := ρ.push Ω
  let T : UnarySchema (n+1) := {
    code := closedₛ cl_recursion_node_m φ (fun i => .bound i.succ.succ) (.bound 1) .newest }
  let R : BinarySchema (n+1) := {code := closedₛ Formula.subset (.bound 1) .newest}
  let H : BinarySchema (n+1) := {code := closedₛ Formula.isDomain kpair_convention_l .newest (.bound 1)}
  have tSat F : T.denote η F ↔ ∃ i, M.mem i Ω ∧ M.IsRecursiveSequence I (φ.denote ρ) F i := by
    have env : (⟨fun i => (Term.bound i.succ.succ).eval (η.push F),(η.push F).free⟩ : Env M n) = ρ := rfl
    simp only [schema_read, T]
    rw [cl_recursion_node_sat_l K φ (hExt := K.1)]
    change (∃ i, M.mem i Ω ∧ M.IsSequenceOfLength I F i ∧ ∀ t, M.mem t i →
      Tc_row_ok_d I φ (⟨fun i => (Term.bound i.succ.succ).eval (η.push F),(η.push F).free⟩ : Env M n) F t) ↔ _
    rw [env]
    rfl
  have rSat F G : R.denote η F G ↔ M.MemberSubset F G := readₛ Formula.satisfies_subset_iff ..
  have hSat F i : H.denote η F i ↔ M.IsDomainOf I i F := readₛ Formula.satisfies_isDomain_iff I ..
  have levels : Mb_class_levels_d T R H η Ω := by
    refine ⟨fun F h => ?_,fun F G i hi tF tG hF hG fg => ?_⟩
    · obtain_dep ⟨i,iΩ,run⟩ := (tSat F).mp h
      exact ⟨i,iΩ,(hSat F i).mpr run.1.2.2⟩
    · obtain_dep ⟨_,_,f⟩ := (tSat F).mp tF
      obtain_dep ⟨_,_,g⟩ := (tSat G).mp tG
      have ext {A B : M.Domain} (af : M.IsSetFunction I A) (bf : M.IsSetFunction I B)
          (ad : M.IsDomainOf I i A) (bd : M.IsDomainOf I i B) (sub : M.MemberSubset A B) : A = B := by
        refine K.1.eq_of_same_members A B fun p => ⟨sub p,?_⟩
        intro hp
        obtain_dep ⟨x,y,tag⟩ := bf.1 p hp
        have xy : Rd_entry_d x y B := ⟨p,tag,hp⟩
        obtain_dep ⟨z,q,tq,hq⟩ := (ad x).mp ((bd x).mpr ⟨y,xy⟩)
        have yz := bf.2 x y z xy ⟨q,tq,sub q hq⟩
        exact kpair_unique_l M K.1 (yz.symm ▸ tq) tag ▸ hq
      rcases fg with eq | fg | gf
      · exact eq
      · exact ext f.1.2.1 g.1.2.1 ((hSat F i).mp hF) ((hSat G i).mp hG) ((rSat F G).mp fg)
      · exact (ext g.1.2.1 f.1.2.1 ((hSat G i).mp hG) ((hSat F i).mp hF) ((rSat G F).mp gf)).symm
  obtain_dep ⟨B,b⟩ := branch T R H η levels
  obtain_dep ⟨F,union⟩ := KP.exists_union K B
  have state {s : M.Domain} (hs : M.mem s B) := (tSat s).mp (b.1 s hs)
  have incl {s : M.Domain} (hs : M.mem s B) : M.MemberSubset s F := fun p hp => (union p).mpr ⟨s,hs,hp⟩
  have own {t a : M.Domain} (ta : Rd_entry_d t a F) : ∃ s, M.mem s B ∧ Rd_entry_d t a s := by
    obtain_dep ⟨p,tag,pF⟩ := ta
    obtain_dep ⟨s,sB,ps⟩ := (union p).mp pF
    exact ⟨s,sB,p,tag,ps⟩
  have lifts {s t a : M.Domain} (hs : M.mem s B) (ta : Rd_entry_d t a s) : Rd_entry_d t a F := by
    obtain_dep ⟨p,hp,ps⟩ := ta
    exact ⟨p,hp,incl hs p ps⟩
  have fn : M.IsSetFunction I F := by
    refine ⟨fun p hp => ?_,fun t a c ta tc => ?_⟩
    · obtain_dep ⟨s,sB,ps⟩ := (union p).mp hp
      obtain_dep ⟨i,_,run⟩ := state sB
      exact run.1.2.1.1 p ps
    · obtain_dep ⟨s,sB,ts⟩ := own ta
      obtain_dep ⟨u,uB,tu⟩ := own tc
      obtain_dep ⟨i,_,srun⟩ := state sB
      obtain_dep ⟨j,_,urun⟩ := state uB
      rcases b.2.1 s sB u uB with eq | su | us
      · exact urun.1.2.1.2 t a c (eq ▸ ts) tu
      · obtain_dep ⟨p,hp,ps⟩ := ts
        exact urun.1.2.1.2 t a c ⟨p,hp,(rSat s u).mp su p ps⟩ tu
      · obtain_dep ⟨p,hp,pu⟩ := tu
        exact srun.1.2.1.2 t a c ts ⟨p,hp,(rSat u s).mp us p pu⟩
  obtain_dep ⟨Y,range⟩ := rd_fun_exists_l K .range F F F
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ cl_recursion_domain_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let σ : Env M 2 := ⟨Fin.cases Y (fun _ => F),fun _ => F⟩
  have sat t : ψ.toUnarySchema.denote σ t ↔ ∃ a, Rd_entry_d t a F := by
    simp only [schema_read, ψ]
    exact (cl_recursion_domain_sat_l K.1 ..).trans ⟨fun ⟨a,_,ta⟩ => ⟨a,ta⟩,
      fun ⟨a,ta⟩ => ⟨a,(range a).mpr ⟨t,ta⟩,ta⟩⟩
  obtain ⟨α,cut⟩ := KP.separation_exists_d K ψ σ Ω
  have bounded {t a : M.Domain} (ta : Rd_entry_d t a F) : M.mem t Ω := by
    obtain_dep ⟨s,sB,ts⟩ := own ta
    obtain_dep ⟨i,iΩ,srun⟩ := state sB
    exact lim.1.transitive i iΩ t ((srun.1.2.2 t).mpr ⟨a,ts⟩)
  have read t : M.mem t α ↔ ∃ a, Rd_entry_d t a F :=
    (cut t).trans ⟨fun h => (sat t).mp h.2,fun ⟨a,ta⟩ => ⟨bounded ta,(sat t).mpr ⟨a,ta⟩⟩⟩
  have oa : M.IsOrdinal α := KP.ordinal_of_transitive_l K (fun t ht x xt => by
    obtain_dep ⟨a,ta⟩ := (read t).mp ht
    obtain_dep ⟨s,sB,ts⟩ := own ta
    obtain_dep ⟨i,_,srun⟩ := state sB
    obtain_dep ⟨y,ys⟩ := (srun.1.2.2 x).mp (srun.1.1.transitive t ((srun.1.2.2 t).mpr ⟨a,ts⟩) x xt)
    exact (read x).mpr ⟨y,lifts sB ys⟩) (fun x hx => lim.1.mem ((cut x).mp hx).1)
  have run : M.IsRecursiveSequence I (φ.denote ρ) F α := by
    refine ⟨⟨oa,fn,read⟩,fun t _ a ta => ?_⟩
    obtain_dep ⟨s,sB,ts⟩ := own ta
    obtain_dep ⟨i,_,srun⟩ := state sB
    have ti := (srun.1.2.2 t).mpr ⟨a,ts⟩
    obtain_dep ⟨d,hr,valid⟩ := srun.2 t ti a ts
    refine ⟨d,⟨hr.1,fun x y => (hr.2 x y).trans (and_congr_right fun xt => ?_)⟩,valid⟩
    refine ⟨lifts sB,fun xy => ?_⟩
    obtain_dep ⟨p,px⟩ := (srun.1.2.2 x).mp (srun.1.1.transitive t ti x xt)
    exact fn.2 x p y (lifts sB px) xy ▸ px
  rcases oa.trichotomy K.1 lim.1 (KP.difference_exists_d K) (KP.intersection_exists_d K α Ω) with eq | hi | gt
  · exact ⟨F,K.1.eq_of_same_members α Ω eq ▸ run⟩
  · obtain ⟨β,hβ⟩ := KP.exists_successor K α
    have βΩ : M.mem β Ω := by
      obtain_dep ⟨γ,gΩ,ag⟩ := lim.2.2 α hi
      have sub : M.MemberSubset β γ := fun t ht => ((hβ t).mp ht).elim
        ((lim.1.mem gΩ).transitive α ag t) (fun e => (K.1.eq_of_same_members t α e).symm ▸ ag)
      rcases (KP.successor_isOrdinal K oa hβ).trichotomy K.1 (lim.1.mem gΩ)
          (KP.difference_exists_d K) (KP.intersection_exists_d K β γ) with eq | bg | gb
      · exact (K.1.eq_of_same_members β γ eq).symm ▸ gΩ
      · exact lim.1.transitive γ gΩ β bg
      · exact (KP.mem_irrefl_d K γ (sub γ gb)).elim
    obtain_dep ⟨a,valid⟩ := step α F hi run
    obtain_dep ⟨G,gs,gr⟩ := Structure.IsSequenceOfLength.exists_append (value := a) K I run.1 (lim.1.mem βΩ) hβ
    have live : M.IsRecursiveSequence I (φ.denote ρ) G β := by
      refine ⟨gs,fun t ht y ty => ?_⟩
      rcases (gr t y).mp ty with ty | ⟨e₁,e₂⟩
      · have ht := (read t).mpr ⟨y,ty⟩
        obtain_dep ⟨s,old,law⟩ := run.2 t ht y ty
        refine ⟨s,⟨old.1,fun x z => (old.2 x z).trans (and_congr_right fun xt => ?_)⟩,law⟩
        exact ⟨fun f => (gr x z).mpr (.inl f),fun g => ((gr x z).mp g).elim id
          (fun e => (KP.mem_irrefl_d K α (oa.transitive t ht α (e.1 ▸ xt))).elim)⟩
      · subst t y
        exact ⟨F,⟨fn.1,fun x y => ⟨fun xy => ⟨(read x).mpr ⟨y,xy⟩,(gr x y).mpr (.inl xy)⟩,
          fun ⟨xα,xy⟩ => ((gr x y).mp xy).elim id (fun e => (KP.mem_irrefl_d K α (e.1 ▸ xα)).elim)⟩⟩,valid⟩
    have gB := b.2.2 G ((tSat G).mpr ⟨β,βΩ,live⟩) (fun s hs => .inr (.inr ((rSat s G).mpr (fun p hp => by
      obtain_dep ⟨x,y,tag⟩ := (show M.IsSetRelation I s from by obtain_dep ⟨_,_,run⟩ := state hs; exact run.1.2.1.1) p hp
      obtain_dep ⟨q,tq,qg⟩ := (gr x y).mpr (.inl (lifts hs ⟨p,tag,hp⟩))
      exact kpair_unique_l M K.1 tq tag ▸ qg))))
    have entry := lifts gB ((gr α a).mpr (.inr ⟨rfl,rfl⟩))
    exact (KP.mem_irrefl_d K α ((read α).mpr ⟨a,entry⟩)).elim
  · exact (KP.mem_irrefl_d K Ω ((cut Ω).mp gt).1).elim

variable {n : Nat} (φ : BinarySchema n) in
private set_predicate Cl_collect_step_d / cl_collect_step_m (e:assign[n] Ω g d F y) in M using I,K.1,φ :=
  ⟪∃ i ∈ Ω, Formula.satisfies_isDomain_iff(i,F) ∧
    ((∃ x, rd_entry0_sat_l(x,i,g) ∧ binary_pred_sat_l(e,x,y)) ∨
      ((¬ ∃ x, rd_entry0_sat_l(x,i,g)) ∧ Formula.satisfies_extensionalEq_iff_eq(y,d)))⟫

private set_predicate Cl_collect_pullback_d / cl_collect_pullback_m (X Y Ω g H p) in M using (Extensional M) :=
  ⟪∃ x ∈ X, ∃ y ∈ Y, kpair0_sat_l(p,x,y) ∧ ∃ i ∈ Ω, rd_entry0_sat_l(x,i,g) ∧ rd_entry0_sat_l(i,y,H)⟫

/-- 对能单射进高度界的任意指标集，类树分支给出实际收集和选择函数。
    沿单射编号递归，在未使用的编号上写固定值，再按原编号拉回整张函数图。 -/
theorem cl_branch_collect_choice_l {n : Nat} {Ω X : M.Domain}
    (lim : M.IsLimitOrdinal Ω) (branch : Mb_branch_schema_d M Ω)
    (φ : BinarySchema n) (ρ : Env M n) (small : M.CardinalLessOrEqual I X Ω)
    (total : ∀ x, M.mem x X → ∃ y, φ.denote ρ x y) :
    ∃ Y F, M.IsSetFunctionFromTo I F X Y ∧ ∀ x y, Rd_entry_d x y F → φ.denote ρ x y := by
  classical
  obtain_dep ⟨g,ig⟩ := small
  let η := ((ρ.push Ω).push g).push Ω
  let e : Fin n → Term (n+5) := fun i => .bound i.succ.succ.succ.succ.succ
  let ψ : BinarySchema (n+3) := {
    code := closedₛ[cl_collect_step_m_freeClosed φ e _ _ _ _ _ (fun _ => rfl) rfl rfl rfl rfl rfl] cl_collect_step_m φ e (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read F y : ψ.denote η F y ↔ ∃ i, M.mem i Ω ∧ M.IsDomainOf I i F ∧
      ((∃ x, Rd_entry_d x i g ∧ φ.denote ρ x y) ∨ (¬ ∃ x, Rd_entry_d x i g) ∧ y = Ω) := by
    simp only [schema_read, ψ]
    exact cl_collect_step_sat_l K φ ((η.push F).push y) e ..
  have step i F (iΩ : M.mem i Ω) (run : M.IsRecursiveSequence I (ψ.denote η) F i) :
      ∃ y, ψ.denote η F y := by
    by_cases hi : ∃ x, Rd_entry_d x i g
    · obtain_dep ⟨x,xi⟩ := hi
      obtain_dep ⟨y,hy⟩ := total x (ig.1.input_mem_of_pairMember xi)
      exact ⟨y,(read F y).mpr ⟨i,iΩ,run.1.2.2,.inl ⟨x,xi,hy⟩⟩⟩
    · exact ⟨Ω,(read F Ω).mpr ⟨i,iΩ,run.1.2.2,.inr ⟨hi,rfl⟩⟩⟩
  obtain_dep ⟨H,run⟩ := cl_branch_recursive_l K lim branch ψ η step
  have valid {x i y : M.Domain} (xi : Rd_entry_d x i g) (iy : Rd_entry_d i y H) : φ.denote ρ x y := by
    have iΩ := ig.1.output_mem_of_pairMember xi
    obtain_dep ⟨B,cut,h⟩ := run.2 i iΩ y iy
    obtain_dep ⟨j,_,dom,h⟩ := (read B y).mp h
    have eq := dom.eq K.1 (run.1.restriction iΩ cut).2.2
    subst j
    rcases h with ⟨z,zi,hy⟩ | ⟨none,_⟩
    · exact ig.2 z x i zi xi ▸ hy
    · exact (none ⟨x,xi⟩).elim
  obtain_dep ⟨Y,range⟩ := rd_fun_exists_l K .range H H H
  obtain_dep ⟨P,prod⟩ := KP.kprod_exists_l K X Y
  let χ : Delta0UnarySchema 5 := {
    code := closedₛ cl_collect_pullback_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
      (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))) }
  let σ : Env M 5 := ⟨fun i => [X,Y,Ω,g,H].get i,fun _ => Ω⟩
  have sat p : χ.toUnarySchema.denote σ p ↔ ∃ x, M.mem x X ∧ ∃ y, M.mem y Y ∧ KPair_d M p x y ∧
      ∃ i, M.mem i Ω ∧ Rd_entry_d x i g ∧ Rd_entry_d i y H := readₛ cl_collect_pullback_sat_l K.1 ..
  obtain_dep ⟨F,cut⟩ := KP.separation_exists_d K χ σ P
  have edge x y : Rd_entry_d x y F ↔ ∃ i, Rd_entry_d x i g ∧ Rd_entry_d i y H := by
    constructor
    · rintro ⟨p,tag,pF⟩
      obtain_dep ⟨x',_,y',_,tag',i,_,xi,iy⟩ := (sat p).mp ((cut p).mp pF).2
      obtain_dep ⟨ex,ey⟩ := kpair_injective_l M tag' tag
      exact ⟨i,ex ▸ xi,ey ▸ iy⟩
    · rintro ⟨i,xi,iy⟩
      obtain_dep ⟨p,tag⟩ := (I).total x y
      have xX := ig.1.input_mem_of_pairMember xi
      have yY := (range y).mpr ⟨i,iy⟩
      exact ⟨p,tag,(cut p).mpr ⟨(prod p).mpr ⟨x,xX,y,yY,tag⟩,
        (sat p).mpr ⟨x,xX,y,yY,tag,i,ig.1.output_mem_of_pairMember xi,xi,iy⟩⟩⟩
  have choose x (hx : M.mem x X) : ∃ y, M.mem y Y ∧ Rd_entry_d x y F := by
    obtain_dep ⟨i,hi,xi⟩ := ig.1.2.2 x hx
    obtain_dep ⟨y,iy⟩ := (run.1.2.2 i).mp hi
    exact ⟨y,(range y).mpr ⟨i,iy⟩,(edge x y).mpr ⟨i,xi,iy⟩⟩
  refine ⟨Y,F,⟨⟨fun p pF => ?_,fun x y z xy xz => ?_⟩,fun x => ?_,choose⟩,fun x y xy => ?_⟩
  · obtain_dep ⟨x,_,y,_,tag,_,_,_⟩ := (sat p).mp ((cut p).mp pF).2
    exact ⟨x,y,tag⟩
  · obtain_dep ⟨i,xi,iy⟩ := (edge x y).mp xy
    obtain_dep ⟨j,xj,jz⟩ := (edge x z).mp xz
    exact run.1.2.1.2 i y z iy (ig.1.1.2 x i j xi xj ▸ jz)
  · exact ⟨fun hx => (choose x hx).imp fun _ hy => hy.2,fun ⟨y,xy⟩ => by
      obtain_dep ⟨i,xi,_⟩ := (edge x y).mp xy
      exact ig.1.input_mem_of_pairMember xi⟩
  · obtain_dep ⟨i,xi,iy⟩ := (edge x y).mp xy
    exact valid xi iy

end YesMetaZFC.SetTheory.Pmax
