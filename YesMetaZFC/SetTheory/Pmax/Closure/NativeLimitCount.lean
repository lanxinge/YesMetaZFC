import YesMetaZFC.SetTheory.Pmax.Closure.NativeLimitProjects

/-! # 极限带标号载体的内部计数 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (K : M.Models KP) in
private set_predicate Cl_limit_count_pick_d / cl_limit_count_pick_m (ω Q i f) in M using K.1 :=
  ⟪∃ c X R, rd_entry0_sat_l(i,c,Q) ∧ kpair0_sat_l(c,X,R) ∧ co_inj0_sat_l(X,ω,f)⟫

private set_predicate Cl_limit_index_d / cl_limit_index_m (α V ω E P a F J ν t y) in M using (Extensional M) :=
  ⟪∃ i ∈ α, ∃ x ∈ V, ∃ n ∈ ν, ∃ m ∈ ω, ∃ f ∈ E, ∃ p ∈ P,
    kpair0_sat_l(t,i,x) ∧ rd_entry0_sat_l(i,n,a) ∧ rd_entry0_sat_l(i,f,F) ∧
    rd_entry0_sat_l(x,m,f) ∧ kpair0_sat_l(p,n,m) ∧ rd_entry0_sat_l(p,y,J)⟫

/-- 阶段的编号可以达到整个 κ。每个阶段的值仍用原计数图编号。 -/
theorem cl_native_limit_count_l (K : M.Models KP) {ω κ ν α Q A p R P J V : M.Domain}
    (sub : M.MemberSubset α κ) (uniform : Sc_uniform_schema_d M κ)
    (choice : M.CardinalLessOrEqual (kp_pair_l K) α ν) (wν : M.MemberSubset ω ν)
    (square : M.IsCartesianProduct (kp_pair_l K) P ν ν)
    (pack : M.IsSetInjectionFromTo (kp_pair_l K) J P ν)
    (tr : M.TransitiveSet V) (aV : M.mem A V) (tags : It_tag_d α Q A p R)
    {D : M.Domain} (qfn : Fn0_d α D Q)
    (count : ∀ i c, Rd_entry_d i c Q → ∃ X S, KPair_d M c X S ∧ M.CardinalLessOrEqual (kp_pair_l K) X ω) :
    M.CardinalLessOrEqual (kp_pair_l K) A ν := by
  obtain ⟨a,afn⟩ := choice
  let φ : BinarySchema 2 := {code := closedₛ cl_limit_count_pick_m (.bound 2) (.bound 3) (.bound 1) .newest}
  let ρ : Env M 2 := ⟨Fin.cases ω (fun _ => Q),fun _ => ω⟩
  have sat i f : φ.denote ρ i f ↔ Cl_limit_count_pick_d ω Q i f := readₛ cl_limit_count_pick_sat_l K ..
  obtain ⟨F,E,ff,read⟩ := uniform φ ρ α sub (fun i hi => by
    obtain ⟨c,_,ic⟩ := qfn.2.1 i hi
    obtain ⟨X,S,tag,f,hf⟩ := count i c ic
    exact ⟨f,(sat i f).mpr ⟨c,X,S,ic,tag,(co_inj0_iff_l K).mpr hf⟩⟩)
  have row {i f : M.Domain} (edge : Rd_entry_d i f F) :
      ∃ c X S, Rd_entry_d i c Q ∧ KPair_d M c X S ∧ M.IsSetInjectionFromTo (kp_pair_l K) f X ω := by
    obtain ⟨c,X,S,ic,tag,hf⟩ := (sat i f).mp (read i f edge)
    exact ⟨c,X,S,ic,tag,(co_inj0_iff_l K).mp hf⟩
  let ψ : Delta0BinarySchema 9 := {
    code := closedₛ cl_limit_index_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)
      (.bound 8) (.bound 9) (.bound 10) (.bound 1) .newest
    delta0 := deltaₛ by
      unfold cl_limit_index_m
      iterate 6 apply Formula.IsDelta0.existsMem
      exact .conj (kpair0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <|
        .conj (rd_entry0_delta_l ..) <| .conj (kpair0_delta_l ..) (rd_entry0_delta_l ..) }
  let η : Env M 9 := ⟨fun i => [α,V,ω,E,P,a,F,J,ν].get i,fun _ => α⟩
  have spec t y : ψ.toBinarySchema.denote η t y ↔ Cl_limit_index_d α V ω E P a F J ν t y :=
    readₛ cl_limit_index_sat_l K.1 ..
  have single {t u y z} (h : Cl_limit_index_d α V ω E P a F J ν t y)
      (g : Cl_limit_index_d α V ω E P a F J ν u z)
      (eq : t = u ∨ y = z) : t = u ∧ y = z := by
    obtain ⟨i,_,x,_,n,_,m,_,f,_,s,_,tag,in',if',xm,pair,sy⟩ := h
    obtain ⟨j,_,w,_,n',_,m',_,g,_,s',_,tag',jn,jg,wm,pair',sz⟩ := g
    rcases eq with rfl | rfl
    · obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
      obtain rfl := afn.1.1.2 i n n' in' jn
      obtain rfl := (fn0_function_l K ff).1.2 i f g if' jg
      obtain ⟨_,_,_,_,_,inj⟩ := row if'
      obtain rfl := inj.1.1.2 x m m' xm wm
      exact ⟨rfl,pack.1.1.2 s y z sy (kpair_unique_l M K.1 pair' pair ▸ sz)⟩
    · obtain rfl := pack.2 s s' y sy sz
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
      obtain rfl := afn.2 i j n in' jn
      obtain rfl := (fn0_function_l K ff).1.2 i f g if' jg
      obtain ⟨_,_,_,_,_,inj⟩ := row if'
      obtain rfl := inj.2 x w m xm wm
      exact ⟨kpair_unique_l M K.1 tag tag',rfl⟩
  obtain ⟨g,fn,edge⟩ := co_bounded_graph_l K ψ η (A := A) (B := ν) (by
    intro t ht
    obtain ⟨i,x,hi,tag,hx⟩ := (tags.nodes t).mp ht
    have xV : M.mem x V := by
      obtain ⟨v,vt,xv⟩ := (kpair_union_l M tag x).mpr (.inr rfl)
      exact tr v (tr t (tr A aV t ht) v vt) x xv
    obtain ⟨f,hf,if'⟩ := ff.2.1 i hi
    obtain ⟨c,X,S,ic,code,inj⟩ := row if'
    obtain ⟨n,hn,in'⟩ := afn.1.2.2 i hi
    obtain ⟨m,hm,xm⟩ := inj.1.2.2 x ((ep_at_read_l qfn ic code).mp hx)
    obtain ⟨s,pair⟩ := (kp_pair_l K).total n m
    have hs := (square s).mpr ⟨n,hn,m,wν m hm,pair⟩
    obtain ⟨y,hy,sy⟩ := pack.1.2.2 s hs
    exact ⟨y,hy,(spec t y).mpr ⟨i,hi,x,xV,n,hn,m,hm,f,hf,s,hs,tag,in',if',xm,pair,sy⟩⟩)
    (fun t _ y z hy hz => (single ((spec t y).mp hy) ((spec t z).mp hz) (.inl rfl)).2)
  exact ⟨g,fn0_function_l K fn,fun t u y ty uy =>
    (single ((spec t y).mp ((edge t y).mp ty).2) ((spec u y).mp ((edge u y).mp uy).2) (.inr rfl)).1⟩

end YesMetaZFC.SetTheory.Pmax
