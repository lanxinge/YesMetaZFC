import YesMetaZFC.SetTheory.Pmax.Closure.NativeLimitRows
import YesMetaZFC.SetTheory.Pmax.Closure.NativeSuccessorTape

/-! # 非零可数极限写回同一实际递归 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K
local notation "W[" src "," R₀ "]" => smdl_structure_l I (R := R₀) (And.left (And.right (And.left src)))

/-- 在原条件中写入极限行表，原递归在所有旧坐标上的限制精确保持。 -/
theorem Co_pmax_condition_d.tape_limit_l {ω Ω z q : M.Domain} (P : Co_pmax_condition_d Z ω Ω z q)
    {ω₀ z₀ E S F α : W[P.src,P.R].Domain}
    (wω : ω₀.val = ω) (zz : z₀.val = z) (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (zero : ∀ x, ¬ M.mem x z) (hΩ : M.IsHartogsNumber I Ω ω) (chain : M.IsSetFunction I E.val)
    (roots : ∀ i p, Rd_entry_d i p E.val → Nonempty (Co_pmax_condition_d Z ω Ω z p))
    (lim : W[P.src,P.R].IsLimitOrdinal α) (ακ : W[P.src,P.R].mem α P.k)
    (tape : W[P.src,P.R].IsRecursiveSequence (kp_pair_l P.kpD) (Cl_tape_next_d P.kpD ω₀ P.k z₀ E S) F α) :
    ∃ (F' r s β b A N J V : W[P.src,P.R].Domain)
        (v : Fin 7 → W[P.src,P.R].Domain) (u : Fin 4 → W[P.src,P.R].Domain),
      W[P.src,P.R].SuccessorOf (v 0) α ∧
      Cl_tape_next_d P.kpD ω₀ P.k z₀ E S F r ∧
      W[P.src,P.R].IsRecursiveSequence (kp_pair_l P.kpD) (Cl_tape_next_d P.kpD ω₀ P.k z₀ E S) F' (v 0) ∧
      W[P.src,P.R].IsRestrictionOf (kp_pair_l P.kpD) F F' α ∧ Rd_entry_d α r F' ∧
      Cl_tape_slots_d r s v u (fun i : Fin 6 => [β,b,A,N,J,V].get i) := by
  let W := W[P.src,P.R]
  let k := P.kpD
  let ι := kp_pair_l k
  have eq : ω₀ = P.w := Subtype.ext (wω.trans P.omega_eq.symm)
  have wo : W.IsOmega ω₀ := eq.symm ▸ P.omega
  have ht : W.IsHartogsNumber ι P.k ω₀ := eq.symm ▸ P.height
  have limκ := co_hartogs_omega_limit_l k wo ht
  have wκ := cl_omega_below_hartogs_l k wo ht
  have uniform : Sc_uniform_schema_d W ω₀ := by
    intro n φ ρ B sub all
    exact co_branch_uniform_l k limκ P.circle.branch φ ρ B
      (fun x hx => ht.1.transitive ω₀ wκ x (sub x hx)) all
  have nw : M.IsOmega ω₀.val := wω.symm ▸ hw
  have sep : Sep_schema_d W := Co_zf_core_d.separates_l P.circle.core
  obtain_dep ⟨B,_,power,_⟩ := P.circle.double_power
  obtain_dep ⟨Codes,codes⟩ := co_scode_circle_l Z k Subtype.val (fun _ _ h => Subtype.ext h)
    (smem_full_l I P.src P.transitive) wo nw ht power sep
  have scale := cl_limit_scale_l Z k sep Subtype.val (fun _ _ h => Subtype.ext h)
    (smem_full_l I P.src P.transitive) wo nw ht lim.1 (.inl ⟨rfl,ακ⟩)
  obtain_dep ⟨T,Qs,Gs,H,As,L,U,C,D,β,b,A,N,J,V,run,keep,_,_,_,_,_,small,higher,sup,_,incoming,_,_,_⟩ :=
    P.tape_limit_rows_l CM wω zz wf hw zero hΩ chain roots lim scale tape
  obtain ⟨rows,βκ⟩ := small rfl
  obtain_dep ⟨η,T',Qs',Gs',H',As',L',U',p,hη,run',pre,_,last,tag⟩ :=
    cl_native_run_append_l k wo codes uniform run rows βκ higher incoming
  let v : Fin 7 → W.Domain := fun i => [η,T',Qs',Gs',H',As',L'].get i
  have cont : Cl_tape_continuous_d α β H' := by
    intro _ x
    constructor
    · intro hx
      obtain_dep ⟨t,δ,tδ,xd⟩ := (sup x).mp hx
      have ht := ((cl_stage_run_native_view_l k run).heights.2 t).mpr ⟨δ,tδ⟩
      exact ⟨t,ht,δ,(pre.heights t δ ht).mpr tδ,xd⟩
    · rintro ⟨t,ht,δ,tδ,xd⟩
      exact (sup x).mpr ⟨t,δ,(pre.heights t δ ht).mp tδ,xd⟩
  have seed : Cl_tape_seed_d S F α L' z₀ := fun t ht =>
    (it_successor_not_limit_l k.1 (lim.1.mem ht.predecessor_mem) ht lim).elim
  obtain_dep ⟨_,_,_,nd,_,_,_,_,union⟩ := rows.1
  obtain_dep ⟨o,_,ow⟩ := wo.1.1
  obtain_dep ⟨Y,oy⟩ := (nd o).mp ow
  obtain_dep ⟨_,_,_,_,βY,_⟩ := rows.root_fields_l k oy
  have βV := (union β).mpr ⟨o,ow,Y,oy,βY⟩
  obtain_dep ⟨g,gi⟩ := rows.2
  obtain_dep ⟨e,fn,onto⟩ := co_stage_enum_kp_l k ⟨g,(co_inj0_iff_l k).mp gi⟩ βV
  obtain_dep ⟨r,s,next,slot⟩ := cl_tape_pack_l k (v := v) (U := z₀) tape.1.2.2 hη run' tag last fn onto seed cont (by
    intro i y t iy a b c slot
    have hi := (tape.1.2.2 i).mpr ⟨y,iy⟩
    have before := cl_tape_state_read_l k tape iy slot
    have sub : W.MemberSubset (a 0) α := fun x hx => ((before.1 x).mp hx).elim
      (tape.1.1.transitive i hi x) (fun same => (k.1.eq_of_same_members x i same).symm ▸ hi)
    exact cl_stage_prefix_native_iff_l.mpr
      ((keep i y t iy a b c slot).1.trans_kp_l k pre sub before.2.1.2.1 run.2.1 run.2.2.2.1))
  obtain_dep ⟨F',out,cut,entry⟩ := cl_recursive_append_l k tape hη next
  exact_pack ⟨F',r,s,β,b,A,N,J,V,v,_,hη,next,out,cut,entry,slot⟩

end YesMetaZFC.SetTheory.Pmax
