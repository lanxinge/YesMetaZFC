import YesMetaZFC.SetTheory.Pmax.Condition.CollapseSeed
import YesMetaZFC.Model.SetTheory.Game.NodeEmbedding

/-! # 可力迫见证进入实际 Pmax 准备壳的遗传大小界 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 在实现句子的背景中，沿实际 NS 正确末腿搬运指定输入，并在同一 Hχ 收齐历史与见证。 -/
theorem co_witness_seed_l {ω Ω μ z c X R κ J P a NS χ K Pow A x : M.Domain}
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) (hμ : M.IsHartogsNumber I μ Ω)
    (ns : Ns_ideal_d Ω NS) (zero : ∀ y, ¬ M.mem y z)
    (root : Co_row_d Z ω c X R κ J P) (count : M.CardinalLessOrEqual I X ω) (aX : M.mem a X)
    (iterable : Co_iterable_d Z ω Ω z c κ J) (xX : M.mem x X)
    (reg : M.IsRegularCardinal I χ) (Ωχ : M.mem Ω χ) (layer : H_d I χ K)
    (pow : M.IsPowerSetOf Pow Ω) (powK : M.mem Pow K) (aK : M.mem A K)
    (ψ : Formula 1 4)
    (witness : ∀ u, Hmem_d I μ u → ∃ y, Hmem_d I μ y ∧
      Formula.satisfies (⟨fun i => [u,y,NS,A].get i,fun _ => A⟩ : Env M 4) ψ) :
    ∃ s : Co_c1_seed_d CM ω Ω z c X κ J a NS K, ∃ e u y D f, M.mem e K ∧
      Rt_tuple_d (fun i : Fin 6 => [s.p,u,y,A,D,f].get i) e ∧ Rd_entry_d x u (s.v 23) ∧
      M.TransitiveSet D ∧ M.mem y D ∧ M.IsSetInjectionFromTo I f D Ω ∧
      Formula.satisfies (⟨fun i => [u,y,NS,A].get i,fun _ => A⟩ : Env M 4) ψ := by
  obtain_dep ⟨S,γ,F,T,Q,G,H,E,d,Y,R',j,J',C,hγ,_,hist,_,_,Ωd,trY,dst,zj,kΩ,JJ,_,trace⟩ :=
    co_condition_align_ns_l CM hw hΩ ns zero root count iterable
  obtain_dep ⟨s,sj,_,_⟩ := co_condition_history_seed_l CM hw hΩ ns zero root count aX hγ hist Ωd trY dst zj kΩ JJ
    trace reg Ωχ layer pow powK
  obtain_dep ⟨i,id⟩ := ZF.exists_identityBijection Z I ω
  have wΩ := (hΩ.2 ω (hw.isOrdinal kp)).mpr ⟨i,id.1⟩
  have regΩ := ZFC.hartogs_regular_l I CM hw ⟨ZF.omega_cardinal_l I Z hw,i,id.1⟩ hΩ
  have inf : M.IsInfiniteCardinal I ω Ω := ⟨regΩ.isCardinal,ZF.exists_inclusionInjection Z I (hΩ.1.transitive ω wΩ)⟩
  have size := co_terminal_size_l Z hw inf regΩ.isLimitOrdinal hγ.predecessor_mem hist Ωd dst.1
  have map := hist.1.elementary z Ω j c X R d Y R' zj hist.2.2.1 Ωd root.model.1 dst.1
  obtain_dep ⟨u,uY,xu⟩ := map.1.1.2.2 x xX
  obtain ⟨iΩ,idΩ⟩ := ZF.exists_identityBijection Z I Ω
  have Ωμ := (hμ.2 Ω hΩ.1).mpr ⟨iΩ,idΩ.1⟩
  obtain_dep ⟨y,yμ,sat⟩ := witness u (ZF.hmem_of_transitive_l I Z trY uY Ωμ size)
  obtain_dep ⟨D,β,tc,bμ,g,ginj⟩ := yμ
  obtain_dep ⟨l,linj⟩ := (hμ.2 β (hμ.1.mem bμ)).mp bμ
  obtain_dep ⟨f,finj⟩ := ZF.exists_compositionInjection Z I ginj linj
  have wχ := reg.isCardinal.1.transitive Ω Ωχ ω wΩ
  have dK := (layer D).mpr (ZF.hmem_of_subset_l I Z reg.isLimitOrdinal tc.1 (fun _ h => h) Ωχ ⟨f,finj⟩)
  have yK := ZF.h_transitive_l I Z layer D dK y tc.2.1
  have ΩK := ZF.h_ordinal_l I Z reg.isLimitOrdinal layer Ωχ
  have fK := ZFC.h_function_l CM hw reg wχ layer dK
    (finj.1.mono_target_l I (ZF.h_transitive_l I Z layer Ω ΩK))
  have uK : M.mem u K := (layer u).mpr (ZF.hmem_of_transitive_l I Z trY uY Ωχ size)
  let v : Fin 6 → M.Domain := fun i => [s.p,u,y,A,D,f].get i
  obtain_dep ⟨e,code⟩ := rt_tuple_exists_l kp v
  have slots : ∀ i, M.mem (v i) K := Fin.cases s.inside (Fin.cases uK (Fin.cases yK
    (Fin.cases aK (Fin.cases dK (Fin.cases fK (fun i => i.elim0))))))
  exact_pack ⟨s,e,u,y,D,f,co_hchi_tuple_l CM hw reg wχ layer code slots,
    code,sj.symm ▸ xu,tc.1,tc.2.1,finj,sat⟩

/-- 同一实际壳回嵌同时反射原历史、见证、大小证书和指定有界矩阵。 -/
theorem co_witness_seed_pull_l {ω Ω z c X κ J a NS K U b R d S j e₀ e x u y A D f : M.Domain}
    (hw : M.IsOmega ω) (trU : M.TransitiveSet U) (trK : M.TransitiveSet K)
    (src : Smem_d I b U R) (dst : Smem_d I d K S) (map : Smap_d I ω b d U K j)
    (h : Co_c1_seed_d CM ω Ω z c X κ J a NS K)
    (code : Rt_tuple_d (fun i : Fin 6 => [h.p,u,y,A,D,f].get i) e)
    (he : Rd_entry_d e₀ e j) (xx : Rd_entry_d x x j) (xu : Rd_entry_d x u (h.v 23))
    (trD : M.TransitiveSet D) (yD : M.mem y D) (finj : M.IsSetInjectionFromTo I f D Ω)
    {ψ : Formula 1 4} (hc : ψ.FreeClosed) (δ : ψ.IsDelta0)
    (sat : Formula.satisfies (⟨fun i => [u,y,NS,A].get i,fun _ => A⟩ : Env M 4) ψ) :
    ∃ (v : Fin 6 → M.Domain) (w : Fin 29 → M.Domain),
      Rt_tuple_d v e₀ ∧ Rt_tuple_d w (v 0) ∧
      (∀ i, Rd_entry_d (v i) ([h.p,u,y,A,D,f].get i) j) ∧ (∀ i, Rd_entry_d (w i) (h.v i) j) ∧
      Rd_entry_d x (v 1) (w 23) ∧ M.TransitiveSet (v 4) ∧ M.mem (v 2) (v 4) ∧
      M.IsSetInjectionFromTo I (v 5) (v 4) (w 18) ∧
      Formula.satisfies (⟨fun i => [v 1,v 2,w 19,v 3].get i,fun _ => v 3⟩ : Env M 4) ψ := by
  obtain_dep ⟨v,vc,ve⟩ := map.tuple_preimage_l Z hw trU trK src dst he code
  obtain_dep ⟨w,wc,we⟩ := map.tuple_preimage_l Z hw trU trK src dst (ve 0) h.code
  let ρ : Env M 9 := ⟨fun i => [x,v 1,v 2,w 19,v 3,v 4,v 5,w 18,w 23].get i,fun _ => v 3⟩
  let η : Env M 9 := ⟨fun i => [x,u,y,NS,A,D,f,Ω,h.v 23].get i,fun _ => A⟩
  have ns' : Rd_entry_d (w 19) NS j := h.ns ▸ we 19
  have Ω' : Rd_entry_d (w 18) Ω j := h.height ▸ we 18
  have entries : ∀ i, Rd_entry_d (ρ.bound i) (η.bound i) j := by
    refine Fin.cases xx (Fin.cases (ve 1) (Fin.cases (ve 2) (Fin.cases ns' ?_)))
    exact Fin.cases (ve 3) (Fin.cases (ve 4) (Fin.cases (ve 5)
      (Fin.cases Ω' (Fin.cases (we 23) (fun t => t.elim0)))))
  have pull (φ : Formula 1 9) (closed : φ.FreeClosed) (bounded : φ.IsDelta0) :=
    (smap_delta_l I Z hw trU trK src dst map φ closed bounded ρ η entries).mpr
  let τ : Fin 4 → Term 9 := fun i => [.bound 1,.bound 2,.bound 3,.bound 4].get i
  have tc i : (τ i).freeSupport = [] := by
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun t => t.elim0)))) i
  have slots (env : Env M 9) : Definitional.Env.substitute env τ =
      (⟨fun i => [env.bound 1,env.bound 2,env.bound 3,env.bound 4].get i,env.free⟩ : Env M 4) := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))),rfl⟩
  have matrix (env : Env M 9) := (Formula.satisfies_bind env τ ψ).trans (Iff.of_eq (congrArg
    (fun r : Env M 4 => Formula.satisfies r ψ) (slots env)))
  refine_pack ⟨v,w,vc,wc,ve,we,?_,?_,?_,?_,(matrix ρ).mp (pull (ψ.bind τ)
    ((Definitional.Formula.freeClosed_bind_iff_of_closed _ tc ψ).mpr hc) (δ.bind_l _)
    ((matrix η).mpr sat))⟩
  · exact (rd_entry0_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 8)).mp
      (pull _ (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl) (rd_entry0_delta_l ..)
        ((rd_entry0_sat_l Z.1 η (.bound 0) (.bound 1) (.bound 8)).mpr xu))
  · exact (Formula.satisfies_isTransitive_iff ρ (.bound 5)).mp
      (pull _ (by simp -implicitDefEqProofs) (Formula.isTransitive_delta0 _)
        ((Formula.satisfies_isTransitive_iff η (.bound 5)).mpr trD))
  · exact (Formula.satisfies_mem_iff ρ (.bound 2) (.bound 5)).mp
      (pull _ ⟨rfl,rfl⟩ (.mem ..) ((Formula.satisfies_mem_iff η (.bound 2) (.bound 5)).mpr yD))
  · exact (co_inj0_iff_l kp).mp ((co_inj0_sat_l Z.1 ρ (.bound 5) (.bound 7) (.bound 6)).mp
      (pull _ (co_inj0_m_freeClosed _ _ _ rfl rfl rfl) (co_inj0_delta_l ..)
        ((co_inj0_sat_l Z.1 η (.bound 5) (.bound 7) (.bound 6)).mpr ((co_inj0_iff_l kp).mpr finj))))

end YesMetaZFC.SetTheory.Pmax
