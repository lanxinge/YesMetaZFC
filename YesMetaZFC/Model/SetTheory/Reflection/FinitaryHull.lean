import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence
import YesMetaZFC.SetTheory.FinitaryHull

/-! # 传递模型内有限元壳的外部最小性

模型内部的闭包由实际 ω 递增链给出。每个内部闭包值仍是背景中的同一
运算值。用这条已有链在背景作内部自然数归纳，得到对背景闭集的最小性。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem rt_fc_hull_l {N : M.Domain} (tr : M.TransitiveSet N)
    (nn : Nonempty {x // M.mem x N}) (ZN : (rt_model_l N nn).Models ZF)
    (w X T D F A : (rt_model_l N nn).Domain) (hw : M.IsOmega w.val)
    (fn : (rt_model_l N nn).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZN)) F D X)
    (seed : (rt_model_l N nn).MemberSubset A X) :
    ∃ Y : (rt_model_l N nn).Domain, Fc_hull_d (kp_pair_l (ZF.modelsKP ZN)) w X T F A Y ∧
      ∀ L, M.MemberSubset A.val L → Fc_closed_d I w.val T.val F.val L → M.MemberSubset Y.val L := by
  let U := rt_model_l N nn
  let J := kp_pair_l (ZF.modelsKP ZN)
  let K := ZF.modelsKP Z
  have wn := rt_omega_l tr nn Z.1 w hw
  obtain_dep ⟨P,Q,Y,_,fq,zero,step,union,hull⟩ := ZF.fc_hull_chain_l J ZN wn fn seed
  have value {B x : U.Domain} (v : Fc_value_d J w T F B x) : Fc_value_d I w.val T.val F.val B.val x.val := by
    obtain_dep ⟨n,s,t,p,hn,hs,ht,hp,hx⟩ := v
    let ρ : Env U 3 := ⟨Fin.cases p (Fin.cases s (fun _ => t)),fun _ => p⟩
    have pair : KPair_d M p.val t.val s.val :=
      (kpair0_sat_l Z.1 ⟨fun k => (ρ.bound k).val,fun k => (ρ.free k).val⟩ .newest (.bound 2) (.bound 1)).mp
        ((rt_model_delta_l tr nn (kpair0_delta_l .newest (.bound 2) (.bound 1)) ρ).mp
          ((kpair0_sat_l ZN.1 ρ .newest (.bound 2) (.bound 1)).mpr hp))
    exact_pack ⟨n.val,s.val,t.val,p.val,hn,
      fn0_function_l K ((rt_fn_l tr nn Z.1 n B s).mp (fn0_of_function_l (ZF.modelsKP ZN) hs)),
      ht,pair,(rt_entry_l tr nn Z.1 p x F).mp hx⟩
  refine ⟨Y,hull,?_⟩
  intro L sub closed
  let ρ : Env M 2 := ⟨Fin.cases L (fun _ => Q.val),fun _ => L⟩
  let φ : UnarySchema 2 := {code := closedₛ .forallE (.imp (rd_entry0_m (.bound 1) .newest (.bound 3))
    (Formula.subset .newest (.bound 2)))}
  have sat n : φ.denote ρ n ↔ ∀ B, Rd_entry_d n B Q.val → M.MemberSubset B L := by
    simp only [φ,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
      rd_entry0_sat_l Z.1,Formula.satisfies_subset_iff]
    rfl
  have bound : ∀ n, M.mem n w.val → ∀ B, Rd_entry_d n B Q.val → M.MemberSubset B L := by
    apply hw.induction (fun n => ∀ B, Rd_entry_d n B Q.val → M.MemberSubset B L)
    · obtain_dep ⟨S,hs⟩ := ZF.separation_exists_d Z φ ρ w.val
      exact ⟨S,fun n => (hs n).trans (and_congr_right fun _ => sat n)⟩
    · intro o ho B hB
      have mem := rd_entry_transitive_l tr Q.property hB
      let o' : U.Domain := ⟨o,mem.1⟩
      let B' : U.Domain := ⟨B,mem.2⟩
      have edge := (rt_entry_l tr nn Z.1 o' B' Q).mpr hB
      have eq := fq.1.2 o' A B' (zero o' (fun x => ho x.val)) edge
      have eq' : A.val = B := congrArg Subtype.val eq
      exact eq' ▸ sub
    · intro n hn ih m nm B hB
      let n' : U.Domain := ⟨n,tr w.val w.property n hn⟩
      have mem := rd_entry_transitive_l tr Q.property hB
      let m' : U.Domain := ⟨m,mem.1⟩
      let B' : U.Domain := ⟨B,mem.2⟩
      obtain_dep ⟨E,_,nE⟩ := fq.2.2 n' hn
      have eL := ih E.val ((rt_entry_l tr nn Z.1 n' E Q).mp nE)
      have law := step n' m' E B' ((rt_successor_l tr nn Z.1 m' n').mpr nm) nE
        ((rt_entry_l tr nn Z.1 m' B' Q).mpr hB)
      intro x hx
      let x' : U.Domain := ⟨x,tr B mem.2 x hx⟩
      exact ((law x').mp hx).elim (eL x) (fun v => closed x (fc_value_mono_l I eL (value v)))
  intro x hx
  obtain_dep ⟨n,B,nB,hxB⟩ := (union ⟨x,tr Y.val Y.property x hx⟩).mp hx
  exact bound n.val (fq.input_mem_of_pairMember nB) B.val ((rt_entry_l tr nn Z.1 n B Q).mp nB) x hxB

end YesMetaZFC.SetTheory.Internal
