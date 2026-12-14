import YesMetaZFC.SetTheory.Pmax.Closure.NativeLimitTape
import YesMetaZFC.SetTheory.Pmax.Closure.NativeConditionSuccessor

/-! # 同一实际条件内的全长 Ulam 递归 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Descriptive Model.Forcing.Internal Ideal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K
local notation "W[" src "," R₀ "]" => smdl_structure_l I (R := R₀) (And.left (And.right (And.left src)))

/-- 三种实际延长共同满足同一个内部公式，故条件自己的分支模式生成全长递归图。 -/
theoremₛ Co_pmax_condition_d.scheduled_tape_l {ω Ω z q : M.Domain} (P : Co_pmax_condition_d Z ω Ω z q)
    {ω₀ z₀ E S δ a A N J V : W[P.src,P.R].Domain}
    (wω : ω₀.val = ω) (zz : z₀.val = z) (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (zero : ∀ x, ¬ M.mem x z) (hΩ : M.IsHartogsNumber I Ω ω) (chain : M.IsSetFunction I E.val)
    (roots : ∀ i p, Rd_entry_d i p E.val → Nonempty (Co_pmax_condition_d Z ω Ω z p))
    (δκ : W[P.src,P.R].mem δ P.k)
    (rows : Cl_countable_rows_native_d P.kpD ω₀ z₀ δ a E A N J V)
    (disjoint : ∀ p q C D, Rd_entry_d p C S → Rd_entry_d q D S → p ≠ q →
      ∀ x, W[P.src,P.R].mem x C → ¬ W[P.src,P.R].mem x D) :
    ∃ (F r s : W[P.src,P.R].Domain) (v : Fin 7 → W[P.src,P.R].Domain) (u : Fin 4 → W[P.src,P.R].Domain),
      W[P.src,P.R].IsRecursiveSequence (kp_pair_l P.kpD) (Cl_tape_next_d P.kpD ω₀ P.k z₀ E S) F P.k ∧
      Rd_entry_d z₀ r F ∧ Cl_tape_slots_d r s v u (fun i : Fin 6 => [δ,a,A,N,J,V].get i) := by
  let W := W[P.src,P.R]
  let k := P.kpD
  let ι := kp_pair_l k
  have eq : ω₀ = P.w := Subtype.ext (wω.trans P.omega_eq.symm)
  have wo : W.IsOmega ω₀ := eq.symm ▸ P.omega
  have ht : W.IsHartogsNumber ι P.k ω₀ := eq.symm ▸ P.height
  have lim := co_hartogs_omega_limit_l k wo ht
  have wκ := cl_omega_below_hartogs_l k wo ht
  have nw : M.IsOmega ω₀.val := wω.symm ▸ hw
  have sep : Sep_schema_d W := Co_zf_core_d.separates_l P.circle.core
  have full := smem_full_l I P.src P.transitive
  have zEmpty (x : M.Domain) : ¬ M.mem x z₀.val := by simpa only [zz] using zero x
  have empty (x : W.Domain) (hx : W.mem x z₀) : False :=
    zEmpty x.val ((smem_member_l I P.src.1 P.src.2 x z₀).mp hx)
  obtain_dep ⟨B,_,power,_⟩ := P.circle.double_power
  obtain_dep ⟨Codes,codes⟩ := co_scode_circle_l Z k (Subtype.val : W.Domain → M.Domain)
    (fun _ _ h => Subtype.ext h) full wo nw ht power sep
  have emptyDom : W.IsDomainOf ι z₀ z₀ := fun x =>
    ⟨fun hx => (empty x hx).elim,fun ⟨_,p,_,hp⟩ => (empty p hp).elim⟩
  obtain_dep ⟨r₀,s₀,v₀,u₀,root,slots⟩ := cl_tape_root_l k (S := S) rows codes (fun ψ η all =>
    co_branch_uniform_l k lim P.circle.branch ψ η ω₀ (ht.1.transitive ω₀ wκ) all)
    wo empty δκ emptyDom
  let φ : BinarySchema 6 := {
    code := closedₛ .conj (cl_tape_next_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest)
      (.imp (Formula.isDomain kpair_convention_l (.bound 4) (.bound 1)) (Formula.extensionalEq .newest (.bound 7))) }
  let ρ : Env W 6 := ⟨fun i => [ω₀,P.k,z₀,E,S,r₀].get i,fun _ => z₀⟩
  let rule (F r : W.Domain) := Cl_tape_next_d k ω₀ P.k z₀ E S F r ∧ (W.IsDomainOf ι z₀ F → r = r₀)
  have sat : φ.denote ρ = rule := by
    funext F r
    let η := (ρ.push F).push r
    apply propext
    apply (BinarySchema.read_open _ _ ρ F r).trans
    exact (Formula.satisfies_conj_iff ..).trans (and_congr
      (cl_tape_next_sat_l k η ..) ((Formula.satisfies_imp_iff ..).trans (imp_congr
        (Formula.satisfies_isDomain_iff ι η (.bound 4) (.bound 1))
        (Formula.satisfies_extensionalEq_iff_eq k.1 η .newest (.bound 7)))))
  have forget {F i} (tape : W.IsRecursiveSequence ι rule F i) :
      W.IsRecursiveSequence ι (Cl_tape_next_d k ω₀ P.k z₀ E S) F i :=
    ⟨tape.1,fun t ht r tr => by
      obtain_dep ⟨D,cut,h⟩ := tape.2 t ht r tr
      exact ⟨D,cut,h.1⟩⟩
  have extend i F (iκ : W.mem i P.k) (tape : W.IsRecursiveSequence ι (φ.denote ρ) F i) :
      ∃ r, φ.denote ρ F r := by
    rw [sat] at tape ⊢
    have old := forget tape
    have nonzero {t} (ti : W.mem t i) (dom : W.IsDomainOf ι z₀ F) : False :=
      empty t ((dom t).mpr ((tape.1.2.2 t).mp ti))
    rcases tape.1.1.classify k.1 with hz | ⟨t,_,succ⟩ | lim
    · have eq := k.1.eq_of_same_members i z₀ (fun x => iff_of_false (hz x) (empty x))
      subst i
      have eqF : F = z₀ := k.1.eq_of_same_members F z₀ fun p =>
        iff_of_false (fun pF => by
          obtain_dep ⟨x,y,tag⟩ := tape.1.2.1.1 p pF
          exact empty x ((tape.1.2.2 x).mpr ⟨y,p,tag,pF⟩)) (empty p)
      exact ⟨r₀,eqF.symm ▸ root,fun _ => rfl⟩
    · obtain_dep ⟨r,tr⟩ := (tape.1.2.2 t).mp succ.predecessor_mem
      obtain_dep ⟨_,s,_,v,u,w,slot,state,_⟩ := cl_tape_next_read_l k old tr
      have hv : v 0 = i := k.1.eq_of_same_members _ _ fun x => (state.1 x).trans (succ x).symm
      have tape' : W.IsRecursiveSequence ι (Cl_tape_next_d k ω₀ P.k z₀ E S) F (v 0) := hv.symm ▸ old
      have next := P.tape_successor_l CM wω zz wf hw zero hΩ chain roots tape' tr slot disjoint
      obtain_dep ⟨A,U,_,_,_,_,_,_,_,raw⟩ := next
      obtain_dep ⟨R,B,c,p,C,T,b,V,g,β,j,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,columns⟩ := raw
      obtain_dep ⟨N',J',a',_,_,_,_,_,archives⟩ := columns
      obtain_dep ⟨F',H,_,_,_,_,_,tail⟩ := archives
      obtain_dep ⟨G',r',s',v',u',_,valid,_,_,_,_,_,_⟩ := tail
      exact ⟨r',valid,fun dom => (nonzero succ.predecessor_mem dom).elim⟩
    · obtain_dep ⟨F',r,s,β,b,A,N,J,V,v,u,_,next,_,_,_,_⟩ :=
        P.tape_limit_l CM wω zz wf hw zero hΩ chain roots lim iκ old
      obtain_dep ⟨t,ht⟩ := lim.2.1
      exact ⟨r,next,fun dom => (nonzero ht dom).elim⟩
  obtain_dep ⟨F,tape⟩ := sat ▸ cl_branch_recursive_l k lim P.circle.branch φ ρ extend
  have zκ := lim.1.empty_mem_of_nonempty k lim.2.1 empty
  obtain_dep ⟨r,zr⟩ := (tape.1.2.2 z₀).mp zκ
  obtain_dep ⟨D,cut,h⟩ := tape.2 z₀ zκ r zr
  have dom : W.IsDomainOf ι z₀ D := fun t => ⟨fun ht => (empty t ht).elim,
    fun ⟨y,ty⟩ => ((cut.2 t y).mp ty).1⟩
  exact_pack ⟨F,r₀,s₀,v₀,u₀,forget tape,h.2 dom ▸ zr,slots⟩

end YesMetaZFC.SetTheory.Pmax
