import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInputDecoder
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDeltaCompile
open scoped YesMetaZFC.Tactic.Slim

/-! # 有界译码条件的真值 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}

/-- 译码器读取当前低槽、高槽和附加参数。其正确性由实际编译的有界源码给出。 -/
def Sbc_slot_d (decode : M.Domain → M.Domain → M.Domain → Prop) (V d g i : M.Domain) : Prop :=
  ∀ j, M.mem j d → Rd_entry_d i j V → ∀ x y u,
    Rd_entry_d i x g → Rd_entry_d j y g → Rd_entry_d d u g → decode x y u

def Sbc_inputs_d (decode : M.Domain → M.Domain → M.Domain → Prop) (D V d b g : M.Domain) : Prop :=
  ∀ i, M.mem i b → ¬ M.mem i D → Sbc_slot_d decode V d g i

def Sbc_reader_d (φ : Sb_src 3) (X A : M.Domain) (decode : M.Domain → M.Domain → M.Domain → Prop) : Prop :=
  ∀ ⦃x y u⦄, M.mem x X → M.mem y X → M.mem u X →
    (φ.read A (fun i => [x,y,u].get i) ↔ decode x y u)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable {φ : Sb_src 3} {decode : M.Domain → M.Domain → M.Domain → Prop}
variable (tr : M.TransitiveSet X) (hs : Spred_d I c X A R)
include tr hs

theoremₛ sbc_reader_l (o : Bool) : ∃ φ : Sb_src 3, Sbc_reader_d φ X A (Sbc_decode_d o) := by
  let ψ := sbc_decode_m o (.bound 0 : Term 3) (.bound 1) (.bound 2)
  have hψ : ψ.IsDelta0 := sbc_decode_delta_l ..
  have cψ : ψ.FreeClosed := by closedₛ
  haveₛ⟨p,read⟩ := pr_delta_src_l I k (.pure hψ) (pr_base_closed_l _ cψ)
  refine ⟨p,?_⟩
  intro x y u xx yx ux
  let N := smdl_structure_l I (R := R) hs.1.2.1
  let ρ : Env N 3 := ⟨fun j => [⟨x,xx⟩,⟨y,yx⟩,⟨u,ux⟩].get j,fun _ => ⟨x,xx⟩⟩
  have eq : (fun i => (ρ.bound i).val) = fun j => [x,y,u].get j := by
    rowₛ
  have val := read hs tr ρ
  rw [eq] at val
  exact val.trans ((pr_base_sat_l I k hs tr ρ ψ hψ).trans (sbc_decode_sat_l Z.1 o _ (.bound 0) (.bound 1) (.bound 2)))

variable (hw : M.IsOmega ω) (tu : M.TransitiveSet U) (wu : M.MemberSubset ω U)
    (sheet : Sbc_sheet_d k U C φ) (spec : Sbc_reader_d φ X A decode)
    (dw : M.mem d ω) (slots : Sbc_slots_d b d V)
    (form : Sfm_d I ω m F) (fu : M.mem F U)
    (space : M.IsFunctionSpace I E ω X) (ge : M.mem g E)
include hw tu wu sheet spec dw slots form fu space ge

/-- 加入一个条件只改变未绑定槽的情形。 -/
theoremₛ Sbc_link_d.read_l (ib : M.mem i b) (link : Sbc_link_d k U C D V d m F i a r) :
    Ssat_d I X R E F m r g ↔ Ssat_d I X R E F m a g ∧ (¬ M.mem i D → Sbc_slot_d decode V d g i) := by
  rcases link with ⟨hid,rfl⟩ | ⟨no,j,jd,ij,z,zm,hit,join⟩
  · exact ⟨fun h => ⟨h,fun bad => (bad hid).elim⟩,And.left⟩
  have ow := hw.isOrdinal k
  have iw := ow.transitive _ dw _ (slots.1 i ib)
  have jw := ow.transitive _ dw j jd
  have code := (sheet fu (wu _ (ow.transitive _ form.1 z zm)) (wu i iw) (wu j jw) (wu d dw)).mp hit
  haveₛ⟨H,ev⟩ := seval_exists_l I Z X R E F form.2.1.1
  have fn := (space g).mp ge
  haveₛ⟨x,xx,ix⟩ := fn.2.2 i iw
  haveₛ⟨y,yx,jy⟩ := fn.2.2 j jw
  haveₛ⟨u,ux,du⟩ := fn.2.2 d dw
  let vals : Fin 3 → M.Domain := fun h => [x,y,u].get h
  have pred := code.read_l I Z form hs tr space ge vals (by rowₛ)
  refine (fillₛ sb_and_read_l via [(sb_and0_read_l tu fu).mp join]).trans
    (and_congr_right fun _ => (pred.trans (spec xx yx ux)).trans ?_)
  refine ⟨?_,fun h => h no j jd ij x y u ix jy du⟩
  intro good _ j' _ ij' x' y' u' ix' jy' du'
  obtain rfl := ((co_inj0_iff_l k).mp slots.2.1).1.1.2 i j j' ij ij'
  obtain rfl := fn.1.2 i x x' ix ix'
  obtain rfl := fn.1.2 j y y' jy jy'
  obtain rfl := fn.1.2 d u u' du du'
  exact good

/-- 读到 b 处时，全部未绑定的低槽恰好通过译码。 -/
theoremₛ Sbc_trace_d.read_l (bw : M.mem b ω) (trace : Sbc_trace_d k U ω C D V d m F q H)
    (edge : Rd_entry_d b r H) :
    Ssat_d I X R E F m r g ↔ Ssat_d I X R E F m q g ∧ Sbc_inputs_d decode D V d b g := by
  have line {i r} (h : Rd_entry_d i r H) : (Num_d 0 i ∧ r = q) ∨
      ∃ j, M.mem j i ∧ ∃ a, M.SuccessorOf i j ∧ Rd_entry_d j a H ∧ Sbc_link_d k U C D V d m F j a r := by
    haveₛ⟨z,tag,zh⟩ := h
    haveₛ⟨_,_,_,_,tag',body⟩ := trace z zh
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
    exact body.imp_right fun ⟨j,ji,a,_,h⟩ => ⟨j,ji,a,h⟩
  -- 只对实际真值行取最小元。任一成功行的前驱也成功，
  -- 任一失败行在该槽条件通过时，其前驱已经失败。
  have pred {i j v} (iw : M.mem i ω) (ji : M.SuccessorOf i j) (ib : M.MemberSubset i b)
      (row : Rd_entry_d i v H) :
      ∃ a, Rd_entry_d j a H ∧ (Ssat_d I X R E F m v g ↔
        Ssat_d I X R E F m a g ∧ (¬ M.mem j D → Sbc_slot_d decode V d g j)) := by
    rcases line row with ⟨zero,_⟩ | ⟨j',ji',a,su,jh,link⟩
    · exact (zero _ ji.predecessor_mem).elim
    obtain rfl := ji.predecessor_eq Z.1 ((hw.members_areOrdinals k i iw).mem ji.predecessor_mem) su
    exact ⟨a,jh,link.read_l Z tr hs hw tu wu sheet spec dw slots form fu space ge (ib _ ji.predecessor_mem)⟩
  constructor
  · intro yes
    obtainₛ W,read := ⟪i ∈ ω | i ⊆ b ∧ ∃ v, rd_entry0_sat_l(i,v,H) ∧ Ssat_d(X,R,E,F,m,v,g)⟫ using I
    have hit := (read _).mpr ⟨bw,fun _ h => h,r,edge,yes⟩
    have back {i} (wi : M.mem i W) :
        Ssat_d I X R E F m q g ∧ Num_d 0 i ∨
        ∃ j, M.mem j W ∧ M.SuccessorOf i j ∧ (¬ M.mem j D → Sbc_slot_d decode V d g j) := by
      haveₛ⟨iw,ib,v,iv,ok⟩ := (read _).mp wi
      rcases line iv with ⟨zero,rfl⟩ | ⟨j,ji,a,su,_,_⟩
      · exact .inl ⟨ok,zero⟩
      haveₛ⟨a,ja,law⟩ := pred iw su ib iv
      have jb : M.MemberSubset j b := fun z h => ib z ((su z).mpr (.inl h))
      exact .inr ⟨j,(read j).mpr ⟨hw.transitive k _ iw _ ji,jb,a,ja,(law.mp ok).1⟩,su,(law.mp ok).2⟩
    constructor
    · haveₛ⟨i,wi,min⟩ := KP.mem_minimal_exists_d k ⟨b,hit⟩
      rcases back wi with h | ⟨j,wj,su,_⟩
      · exact h.1
      exact (min j wj su.predecessor_mem).elim
    intro i ib
    obtainₛ P,cut := ⟪j ∈ W | i ∈ j⟫
    haveₛ⟨j,jp,min⟩ := KP.mem_minimal_exists_d k ⟨b,(cut b).mpr ⟨hit,ib⟩⟩
    haveₛ⟨wj,ij⟩ := (cut _).mp jp
    rcases back wj with h | ⟨a,wa,su,ok⟩
    · exact (h.2 _ ij).elim
    have eq := ((su i).mp ij).resolve_left fun ia => min a ((cut _).mpr ⟨wa,ia⟩) su.predecessor_mem
    exact (Z.1.eq_of_same_members i a eq).symm ▸ ok
  rintro ⟨start,all⟩
  apply Classical.byContradiction
  intro no
  obtainₛ W,read := ⟪i ∈ ω | i ⊆ b ∧ ∃ v, rd_entry0_sat_l(i,v,H) ∧ ¬ Ssat_d(X,R,E,F,m,v,g)⟫ using I
  haveₛ⟨i,wi,min⟩ := KP.mem_minimal_exists_d k ⟨b,(read _).mpr ⟨bw,fun _ h => h,r,edge,no⟩⟩
  haveₛ⟨iw,ib,v,iv,bad⟩ := (read _).mp wi
  rcases line iv with ⟨_,rfl⟩ | ⟨j,ji,a,su,_,_⟩
  · exact bad start
  haveₛ⟨a,ja,law⟩ := pred iw su ib iv
  exact min j ((read j).mpr ⟨hw.transitive k _ iw _ ji,fun z h => ib _ ((su z).mpr (.inl h)),
    a,ja,fun ok => bad (law.mpr ⟨ok,all _ (ib _ ji)⟩)⟩) ji

end YesMetaZFC.SetTheory.InnerModel
