import YesMetaZFC.SetTheory.Pmax.Closure.InitialRowNative
import YesMetaZFC.SetTheory.Pmax.Closure.NativeRowImage
import YesMetaZFC.SetTheory.Pmax.Closure.NativeNextArchive
import YesMetaZFC.SetTheory.Pmax.Closure.NativeNextLegs
import YesMetaZFC.SetTheory.Pmax.Closure.NativeSuccessorTape
import YesMetaZFC.SetTheory.Pmax.Condition.ConditionNative

/-! # 同一实际条件内的完整后继步 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal Ideal
universe u v
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K
local notation "W[" src "," R₀ "]" => smdl_structure_l I (R := R₀) (And.left (And.right (And.left src)))

/-- 后继结果保留实际种子、共同商、行表和写回的递归图。 -/
noncomputable def Cl_condition_successor_d {W : Structure.{v}} (kP : W.Models KP) (e : W.Domain → M.Domain)
    (Ω : M.Domain) (ω₀ κ z₀ E S G k : W.Domain) (v : Fin 7 → W.Domain) (w : Fin 6 → W.Domain) : Prop :=
  ∃ A U : W.Domain, W.mem A U ∧ W.MemberSubset U (w 5) ∧ FilterZF.Sf_ultra_d (w 5) (w 0) U ∧ Cl_normal_d (w 5) (w 0) U ∧
    (∀ i J C, Rd_entry_d i J (w 4) → W.mem C J → ¬ W.mem C U) ∧
    (∀ C, Cl_tape_request_d S G (v 6) k (w 0) (w 5) (w 4) C → W.mem C U) ∧
    (Cl_tape_request_d S G (v 6) k (w 0) (w 5) (w 4) A ∨
      A = w 0 ∧ ¬ ∃ C, Cl_tape_request_d S G (v 6) k (w 0) (w 5) (w 4) C) ∧
    ∃ R F c p C T b V q β j : W.Domain,
      Rd_fun_d .mem (w 5) (w 5) (w 5) R ∧ (∀ f, W.mem f F ↔ W.mem f (w 5) ∧ Fn0_d (w 0) (w 5) f) ∧
      Rp_model_d (kp_pair_l kP) (w 0) (w 5) U R c F p C T ∧ Cl_const0_d (w 0) F p (w 0) b ∧
      Wc_iso_d C T V q ∧ Rd_entry_d b β q ∧ W.IsOrdinal β ∧ W.mem β κ ∧
      W.CardinalLessOrEqual (kp_pair_l kP) V ω₀ ∧ W.IsSetInjectionFromTo (kp_pair_l kP) j (w 5) V ∧
      Rd_entry_d (w 0) β j ∧ W.mem (w 0) β ∧
      (∀ x y, Rd_entry_d x y j ↔ W.mem x (w 5) ∧ ∃ d, Cl_const0_d (w 0) F p x d ∧ Rd_entry_d d y q) ∧
      (∀ n, W.mem n (w 0) → Rd_entry_d n n j) ∧
      (∀ C y, W.MemberSubset C (w 0) → Rd_entry_d C y j → (W.mem (w 0) y ↔ W.mem C U)) ∧
      (∃ H, M.IsUnionOf (e β) H ∧
        (∀ θ, M.mem θ H ↔ ∃ i Y, Rd_entry_d i Y (e (w 3)) ∧ ∀ x, M.mem x θ ↔ M.mem x Y ∧ M.IsOrdinal x)) ∧
      ∃ N' J' a' : W.Domain, Fn0_d ω₀ V N' ∧ Fn0_d ω₀ V J' ∧ Rd_entry_d (w 1) a' j ∧
        (∀ i A, Rd_entry_d i A N' ↔ ∃ Y, Rd_entry_d i Y (w 3) ∧ Rd_entry_d Y A j) ∧
        (∀ i A, Rd_entry_d i A J' ↔ ∃ L, Rd_entry_d i L (w 4) ∧ Rd_entry_d L A j) ∧
        ∃ F' H : W.Domain, Cl_countable_rows_native_d kP ω₀ z₀ β a' E F' N' J' V ∧
          Cl_limit_row_table_d CM (e ω₀) Ω (e z₀) (e β) (e a') (e E) (e F') (e N') (e J') (e V) ∧
          W.IsSetFunction (kp_pair_l kP) H ∧ W.IsDomainOf (kp_pair_l kP) ω₀ H ∧
          (∀ i Y A f c R d S, Rd_entry_d i Y (w 3) → Rd_entry_d i A N' → Rd_entry_d i f H →
            Smem_d (kp_pair_l kP) c Y R → Smem_d (kp_pair_l kP) d A S →
            Smap_d (kp_pair_l kP) ω₀ c d Y A f ∧ ∀ x y, Rd_entry_d x y f ↔ W.mem x Y ∧ Rd_entry_d x y j) ∧
          ∃ (G' r' s' : W.Domain) (v' : Fin 7 → W.Domain) (u' : Fin 4 → W.Domain),
            W.SuccessorOf (v' 0) (v 0) ∧ Cl_tape_next_d kP ω₀ κ z₀ E S G r' ∧
            W.IsRecursiveSequence (kp_pair_l kP) (Cl_tape_next_d kP ω₀ κ z₀ E S) G' (v' 0) ∧
            W.IsRestrictionOf (kp_pair_l kP) G G' (v 0) ∧ Rd_entry_d (v 0) r' G' ∧
            Cl_tape_slots_d r' s' v' u' (fun i : Fin 6 => [β,a',F',N',J',V].get i) ∧
            u' 3 = U ∧ It_map_d (v' 6) k (v 0) j

/-- 直接从实际前段读取末行表，选种子并构造同一条件中的首个或任意后继值。 -/
theorem Co_pmax_condition_d.tape_successor_l {ω Ω z q : M.Domain} (P : Co_pmax_condition_d Z ω Ω z q)
    {ω₀ z₀ E S G k r s : W[P.src,P.R].Domain}
    {v : Fin 7 → W[P.src,P.R].Domain} {u : Fin 4 → W[P.src,P.R].Domain} {w : Fin 6 → W[P.src,P.R].Domain}
    (wω : ω₀.val = ω) (zz : z₀.val = z) (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (zero : ∀ x, ¬ M.mem x z) (hΩ : M.IsHartogsNumber I Ω ω) (chain : M.IsSetFunction I E.val)
    (roots : ∀ i p, Rd_entry_d i p E.val → Nonempty (Co_pmax_condition_d Z ω Ω z p))
    (tape : W[P.src,P.R].IsRecursiveSequence (kp_pair_l P.kpD) (Cl_tape_next_d P.kpD ω₀ P.k z₀ E S) G (v 0))
    (kr : Rd_entry_d k r G) (slot : Cl_tape_slots_d r s v u w)
    (disjoint : ∀ p q C D, Rd_entry_d p C S → Rd_entry_d q D S → p ≠ q →
      ∀ x, W[P.src,P.R].mem x C → ¬ W[P.src,P.R].mem x D) :
    Cl_condition_successor_d CM P.kpD Subtype.val Ω ω₀ P.k z₀ E S G k v w := by
  let W := W[P.src,P.R]
  let e : W.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I P.src P.transitive
  have eq : ω₀ = P.w := Subtype.ext (wω.trans P.omega_eq.symm)
  have wo : W.IsOmega ω₀ := eq.symm ▸ P.omega
  have ht : W.IsHartogsNumber (kp_pair_l P.kpD) P.k ω₀ := eq.symm ▸ P.height
  have hw₀ : M.IsOmega ω₀.val := wω.symm ▸ hw
  have hΩ₀ : M.IsHartogsNumber I Ω ω₀.val := wω.symm ▸ hΩ
  have zz₀ x : ¬ M.mem x z₀.val := zz.symm ▸ zero x
  have roots₀ : ∀ i p, Rd_entry_d i p E.val → Nonempty (Co_pmax_condition_d Z ω₀.val Ω z₀.val p) :=
    fun i p ip => by simpa only [wω,zz] using roots i p ip
  have sep : Sep_schema_d W := Co_zf_core_d.separates_l P.circle.core
  obtain_dep ⟨B,_,power,_⟩ := P.circle.double_power
  obtain_dep ⟨C,codes⟩ := co_scode_circle_l Z P.kpD e ei full wo hw₀ ht power sep
  have lim := co_hartogs_omega_limit_l P.kpD wo ht
  have wκ := cl_omega_below_hartogs_l P.kpD wo ht
  have uniform : Sc_uniform_schema_d W ω₀ := by
    intro n φ ρ A sub total
    exact co_branch_uniform_l P.kpD lim P.circle.branch φ ρ A (fun x hx => ht.1.transitive ω₀ wκ x (sub x hx)) total
  have state := cl_tape_state_read_l P.kpD tape kr slot
  have len := state.1
  have old := state.2.2.1.2.2.1
  have rows := (cl_countable_rows_iff_l CM wf hw₀ roots₀).mp (cl_countable_rows_image_l K P.kpD e ei full old)
  have theory := rows.toCl_row_core_d.ideal_source_l CM P.kpD e ei full old
  obtain_dep ⟨A,U,au,sub,ultra,norm,avoid,meets,choice⟩ := cl_tape_last_seed_l P.kpD sep wo len tape kr slot theory disjoint
  refine_pack ⟨A,U,au,sub,ultra,norm,avoid,meets,choice,?_⟩
  obtain_dep ⟨R,F,c,p,C,T,f,b,V,q,β,j,rel,pool,model,fb,constant,col,bβ,ord,count,vc,inj,jβ,lt,read,fix,trace,heights,columns⟩ :=
    cl_common_collapse_native_l CM P.kpD sep e ei full wf hw₀ zz₀ hΩ₀ chain rows wo old sub ultra norm avoid
  have crit : Cl_const0_d (w 0) F p (w 0) b := ⟨f,model.map.projection.input_mem_of_pairMember fb,fb,
    fun i hi => (constant i (w 0)).mpr ⟨hi,rfl⟩⟩
  have βκ := (ht.2 β ord).mpr count
  refine_pack ⟨R,F,c,p,C,T,b,V,q,β,j,rel,pool,model,crit,col,bβ,ord,βκ,vc,inj,jβ,lt,read,fix,trace,heights,?_⟩
  obtain_dep ⟨N',J',a',nf,jf,aa,nRead,jRead,F₀,next₀,_,ambient⟩ := columns
  obtain_dep ⟨F',_,nextCore⟩ := cl_archives_native_l CM P.kpD e ei full uniform nf jf chain hw₀ next₀.toCl_row_core_d
  have next : Cl_limit_row_table_d CM (e ω₀) Ω (e z₀) (e β) (e a') (e E) (e F') (e N') (e J') (e V) :=
    ⟨nextCore,next₀.count⟩
  obtain_dep ⟨g,gf⟩ := vc
  have injV := image_injection_l (hEN := Z.1) (hPN := KP.exists_pair K) e ei full gf
  have nextNative := cl_countable_rows_source_l CM P.src P.transitive P.kpD next.toCl_row_core_d injV
  obtain_dep ⟨H,hf,hd,legs⟩ := cl_native_next_legs_l Z P.kpD e ei full wf sep wo hw₀ lim P.circle.branch
    (ht.1.transitive ω₀ wκ) power codes uniform old nextNative ambient
  exact_pack ⟨N',J',a',nf,jf,aa,nRead,jRead,F',H,nextNative,next,hf,hd,legs,
    cl_tape_successor_next_l P.kpD wo len codes uniform tape kr slot nextNative ord βκ lt jβ aa fix inj.1 hf hd
      nRead legs avoid meets trace⟩

end YesMetaZFC.SetTheory.Pmax
