import YesMetaZFC.Model.SetTheory.Internal.SmallSkolemSyntax
import YesMetaZFC.SetTheory.Card.FiniteSequenceSyntax

/-! # 全内部有限赋值域的有界检验 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

variable (hE : Extensional M) in
set_predicate Sft_fseq_d / sft_fseq_m (ω X J) in M using hE :=
  ⟪(∃ o ∈ J, num0_sat_l[0] (o)) ∧ (∀ f ∈ J, ∃ n ∈ ω, Fn0_d(n,X,f)) ∧
    ∀ n ∈ ω, ∀ m ∈ ω, KP.succ0_sat_l(m,n) → ∀ f ∈ J, Fn0_d(n,X,f) →
      ∀ x ∈ X, ∃ g ∈ J, Fn0_d(m,X,g) ∧ f ⊆ g ∧ rd_entry0_sat_l(n,x,g)⟫

theorem sft_fseq_delta_l {m} (ω X J : Term m) : (sft_fseq_m ω X J).IsDelta0 :=
  .conj (.existsMem _ (num0_delta_l 0 _))
    (.conj (.forallMem _ (.existsMem _ (fn0_delta_l ..)))
      (.forallMem _ (.forallMem _ (.imp (KP.succ0_delta_l ..)
        (.forallMem _ (.imp (fn0_delta_l ..) (.forallMem _ (.existsMem _
          (.conj (fn0_delta_l ..) (.conj (.atom _ _ _) (rd_entry0_delta_l ..)))))))))))

variable (Z : M.Models ZF)
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 只检查空赋值、类型和一步追加，即可恢复整个内部有限赋值域。 -/
theorem sft_fseq_iff_l {ω X J : M.Domain} (hw : M.IsOmega ω) :
    Sft_fseq_d ω X J ↔ Fseq_space_d I ω X J := by
  constructor
  · rintro ⟨⟨o,oj,empty⟩,typed,step⟩
    let ρ : Env M 2 := ⟨Fin.cases X (fun _ => J),fun _ => X⟩
    let φ : UnarySchema 2 := {
      body := .forallE (.imp (fn0_m (.bound 1) (.bound 2) .newest) (.mem .newest (.bound 3))) }
    have spec n : φ.denote ρ n ↔ ∀ f, Fn0_d n X f → M.mem f J := by
      simp only [φ,UnarySchema.denote,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
        fn0_sat_l Z.1,Formula.satisfies_mem_iff]
      rfl
    have all n (nw : M.mem n ω) : φ.denote ρ n := by
      obtain ⟨D,bad⟩ := ZF.separation_exists_d Z φ.neg ρ n
      refine ((hw.isOrdinal kp).mem nw).inductionWithin (fun m => φ.denote ρ m) ⟨D,?_⟩ ?_
      · intro m
        simpa only [UnarySchema.neg,UnarySchema.denote,Formula.satisfies_neg_iff] using bad m
      · intro m _ hm ih
        apply (spec m).mpr
        intro f ff
        by_cases ne : ∃ i, M.mem i m
        · have mw := hm.elim (fun e => e ▸ nw) (fun h => hw.transitive kp n nw m h)
          obtain ⟨l,lw,sl⟩ := hw.exists_predecessor_of_mem_of_nonempty Z mw ne
          obtain ⟨p,cut⟩ := ZF.exists_restriction Z I f l
          have sub : M.MemberSubset l m := fun _ h => (sl _).mpr (.inl h)
          have pp := fn0_of_function_l kp (cut.isSetFunctionFromTo (fn0_function_l kp ff) sub)
          have pj := (spec l).mp (ih l sl.predecessor_mem) p pp
          obtain ⟨x,hx,lx⟩ := ff.2.1 l sl.predecessor_mem
          obtain ⟨g,gj,gg,pg,lg⟩ := step l lw m mw sl p pj pp x hx
          have graph i y (iy : Rd_entry_d i y f) : Rd_entry_d i y g := by
            rcases (sl i).mp (ff.bound_l iy).1 with il | eq
            · obtain ⟨q,hq,hp⟩ := (cut.2 i y).mpr ⟨il,iy⟩
              exact ⟨q,hq,pg q hp⟩
            · have e := Z.1.eq_of_same_members i l eq
              subst i
              exact ff.2.2 l sl.predecessor_mem y (ff.bound_l iy).2 x hx iy lx ▸ lg
          have eq := Structure.IsSetRelation.eq_of_pairMember_iff Z.1
            (fn0_function_l kp ff).1.1 (fn0_function_l kp gg).1.1 fun i y =>
            ⟨graph i y,fun iy => by
              obtain ⟨x,hx,ix⟩ := ff.2.1 i (gg.bound_l iy).1
              exact gg.2.2 i (gg.bound_l iy).1 x hx y (gg.bound_l iy).2 (graph i x ix) iy ▸ ix⟩
          exact eq.symm ▸ gj
        · have eq := Z.1.eq_of_same_members f o fun x =>
            iff_of_false (fun h => (ff.1 x h).elim fun i hi => ne ⟨i,hi.1⟩) (empty x)
          exact eq.symm ▸ oj
    intro f
    exact ⟨fun hf => (typed f hf).imp fun n h => ⟨h.1,fn0_function_l kp h.2⟩,
      fun ⟨n,nw,h⟩ => (spec n).mp (all n nw) f (fn0_of_function_l kp h)⟩
  · intro Jf
    obtain ⟨o,zero,ow⟩ := hw.1.1
    have e := Structure.IsSequenceOfLength.empty I zero
    have ofn : M.IsSetFunctionFromTo I o o X := ⟨e.2.1,e.2.2,fun i h => (zero i h).elim⟩
    refine ⟨⟨o,(Jf o).mpr ⟨o,ow,ofn⟩,zero⟩,fun f hf => ((Jf f).mp hf).imp fun n hn =>
      ⟨hn.1,fn0_of_function_l kp hn.2⟩,?_⟩
    intro n nw m mw s f _ ff x hx
    have fn := fn0_function_l kp ff
    obtain ⟨g,hg,entries⟩ := Structure.IsSequenceOfLength.exists_append (value := x) kp I
      ⟨(hw.isOrdinal kp).mem nw,fn.1,fn.2.1⟩ ((hw.isOrdinal kp).mem mw) s
    have gf : M.IsSetFunctionFromTo I g m X := ⟨hg.2.1,hg.2.2,fun i hi => by
      rcases (s i).mp hi with h | eq
      · obtain ⟨y,hy,iy⟩ := fn.2.2 i h
        exact ⟨y,hy,(entries i y).mpr (.inl iy)⟩
      · have e := Z.1.eq_of_same_members i n eq
        exact ⟨x,hx,(entries i x).mpr (.inr ⟨e,rfl⟩)⟩⟩
    refine ⟨g,(Jf g).mpr ⟨m,mw,gf⟩,fn0_of_function_l kp gf,?_,
      (entries n x).mpr (.inr ⟨rfl,rfl⟩)⟩
    intro p hp
    obtain ⟨i,y,hp₀⟩ := fn.1.1 p hp
    obtain ⟨q,hq,h⟩ := (entries i y).mpr (.inl ⟨p,hp₀,hp⟩)
    exact (I).unique hq hp₀ ▸ h

end YesMetaZFC.SetTheory.Internal
