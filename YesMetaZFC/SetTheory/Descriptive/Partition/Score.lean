import YesMetaZFC.SetTheory.Descriptive.Partition.BlockIndex
open scoped YesMetaZFC.Tactic.Slim

/-! # 从两份实数码读出同一递增序列

用下切集读上确界。x 在第 s 个上确界以下，当且仅当该块至少
一行、至少一方在阶段 x 结束时还没有记录。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Kv_score_d / kv_score_m (ω τ δ H G c u f) in M using J :=
  ⟪Fn0_d(τ,δ,f) ∧ ∀ s h, Rd_entry_d(s,h,f) → ∀ x ∈ δ, ∀ T, Rd_entry_d(x,T,G) →
    (x ∈ h ↔ ∃ n i, Kv_cell_d(ω,τ,s,n,i) ∧ (¬ Kt_row_d(H,T,c,i) ∨ ¬ Kt_row_d(H,T,u,i)))⟫

theoremₛ Kv_score_d.swap_l {ω τ δ H G c u f} (h : Kv_score_d I ω τ δ H G c u f) :
    Kv_score_d I ω τ δ H G u c f := by
  refine ⟨h.1,fun s a sa x hx T xt => (h.2 s a sa x hx T xt).trans ?_⟩
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => or_comm

theoremₛ Kv_score_d.unique_l {ω τ δ H G c u f g} (od : M.IsOrdinal δ)
    (full : ∀ x, M.mem x δ → ∃ T, Rd_entry_d x T G)
    (left : Kv_score_d I ω τ δ H G c u f) (right : Kv_score_d I ω τ δ H G c u g) : f = g := by
  apply left.1.ext_l Z.1 right.1
  intro s hs
  obtain ⟨a,ha,sa⟩ := left.1.2.1 s hs
  obtain ⟨b,hb,sb⟩ := right.1.2.1 s hs
  have eq : a = b := by
    apply Z.1.eq_of_same_members
    intro x
    by_cases hx : M.mem x δ
    · obtain ⟨T,xt⟩ := full x hx
      exact (left.2 s a sa x hx T xt).trans (right.2 s b sb x hx T xt).symm
    · exact iff_of_false (fun h => hx (od.transitive _ ha _ h)) (fun h => hx (od.transitive _ hb _ h))
  exact ⟨a,sa,eq.symm ▸ sb⟩

structure Kv_code_d (H U G γ c p : M.Domain) : Prop where
  total : ∀ i, M.mem i γ → Kt_row_d H U c i
  read : ∀ i a, Rd_entry_d i a p → ∀ y, M.mem y U → Mc_hit_d H c i y → Ac_first_d G y a

variable {ω B F E V L R γ H K z o δ G U D : M.Domain} (run : Kt_run_d I ω B F E V L R γ H K z o δ G U D)
  {τ m A f p c : M.Domain} (ot : M.IsOrdinal τ) (mult : M.IsOrdinalMultiplication I γ ω τ)
  (jump : Kp_jump_d I δ m) (family : Kl_family_d I ω δ m A) (inc : Kp_inc_d τ A f)
  (fn : M.IsSetFunctionFromTo I p γ δ) (flat : ∀ i t, Rd_entry_d i t p ↔ Kv_line_d I ω τ δ m f i t)
  (code : Kv_code_d H U G γ c p)
include run fn code

theoremₛ Kv_code_d.threshold_l {i a x T} (ia : Rd_entry_d i a p) (hx : M.mem x δ)
    (xt : Rd_entry_d x T G) : Kt_row_d H T c i ↔ a = x ∨ M.mem a x := by
  constructor
  · rintro ⟨y,hy,hit⟩
    exact run.chain.first_le_l Z (fn.output_mem_of_pairMember ia) hx
      (code.read i a ia y (run.chain.mono_l xt run.chain.top hx y hy) hit) xt hy
  · intro le
    obtain ⟨y,hy,hit⟩ := code.total i ((fn.2.1 i).mpr ⟨a,ia⟩)
    obtain ⟨⟨S,as',ys⟩,_⟩ := code.read i a ia y hy hit
    refine ⟨y,?_,hit⟩
    rcases le with rfl | ax
    · exact run.chain.single as' xt ▸ ys
    · exact run.chain.mono_l as' xt ax y ys

include ot mult jump family inc flat

theoremₛ Kv_code_d.head_l {i a T} (ia : Rd_entry_d i a p) (at' : Rd_entry_d a T G) :
    Kt_head_d H T c i := by
  have hw := run.base.1
  have ha := fn.output_mem_of_pairMember ia
  refine ⟨(code.threshold_l Z run fn ia ha at').mpr (Or.inl rfl),fun j ji => ?_⟩
  have og := ZF.ordinalMultiplication_isOrdinal Z I (hw.isOrdinal k) ot mult
  obtain ⟨d,_,jd⟩ := fn.2.2 _ (og.transitive _ ((fn.2.1 i).mpr ⟨a,ia⟩) _ ji)
  refine (code.threshold_l Z run fn jd ha at').mpr (Or.inr ?_)
  exact ((flat j d).mp jd).increasing_l Z hw ot jump family inc ((flat i a).mp ia) ji

theoremₛ Kv_code_d.score_l {b r u}
    (rate : ∀ a j, Rd_entry_d a j m → Kp_target_d I b ω B F E V L R γ H r G a j)
    (hc : M.mem c B) (hu : M.mem u B) (ans : Alt_map_d I b ω B F E V L R r c u) :
    Kv_score_d I ω τ δ H G c u f := by
  have hw := run.base.1
  have od := jump.ord
  refine ⟨inc.1.mono_target_l family.sub,fun s h sh x hx T xt => ⟨?_,?_⟩⟩
  · intro xh
    obtain ⟨g,blk⟩ := family.block h (inc.1.bound_l sh).2
    obtain ⟨_,_,it,_⟩ := id blk
    obtain ⟨n,a,na,xa⟩ := (it.2 x).mp xh
    obtain ⟨i,cell⟩ := kv_cell_l Z (hw.isOrdinal k) ot (inc.1.bound_l sh).1 ((it.1.1.2.1 n).mpr ⟨a,na⟩)
    have ia := (flat i a).mpr ⟨s,n,h,g,cell,sh,blk,na⟩
    refine ⟨n,i,cell,Or.inl fun row => ?_⟩
    rcases (code.threshold_l Z run fn ia hx xt).mp row with rfl | ax
    · exact KP.mem_irrefl_d k a xa
    · exact KP.mem_irrefl_d k x ((od.mem hx).transitive _ ax _ xa)
  · rintro ⟨n,i,cell,no⟩
    obtain ⟨g,blk⟩ := family.block h (inc.1.bound_l sh).2
    obtain ⟨_,_,it,_⟩ := id blk
    obtain ⟨a,ha,na⟩ := it.1.1.2.2 _ cell.2.1
    have ia := (flat i a).mpr ⟨s,n,h,g,cell,sh,blk,na⟩
    obtain ⟨l,succ,hl⟩ := hw.1.2 n cell.2.1
    obtain ⟨j,hj,lj⟩ := it.1.1.2.2 l hl
    have aj := it.1.2.2 _ _ _ _ succ na lj
    have jh := it.lt_l Z hw jump lj
    have hd := family.sub _ (inc.1.bound_l sh).2
    obtain ⟨Q,jq⟩ := run.chain.total j hj
    have impossible (sub : M.MemberSubset Q T) : False := by
      rcases no with no | no
      · exact no (((code.threshold_l Z run fn ia hj jq).mpr (Or.inr (jump.step aj))).mono_l sub)
      obtain ⟨_,S,W,as',early,check⟩ := rate _ _ aj
      exact no ((check _ hc _ hu ans i (cell.mem_l Z (hw.isOrdinal k) ot mult)
        (code.head_l Z run ot mult jump family inc fn flat ia as')).mono_l fun y hy =>
          sub y (run.chain.extend_l jq ((early y).mp hy)))
    rcases od.compare_eq_l Z.1 hj hx with rfl | jx | xj
    · exact (impossible (run.chain.single jq xt ▸ fun _ h => h)).elim
    · exact (impossible (run.chain.mono_l jq xt jx)).elim
    · exact (od.mem hd).transitive _ jh _ xj

end YesMetaZFC.SetTheory.Descriptive
