import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInputDecoder
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDeltaCompile

/-! # 有界译码条件的真值 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}

variable (e : Extensional M) (o : Bool) in
set_predicate Sbc_slot_d / sbc_slot_m (V d g i) in M using e,o :=
  ⟪∀ j ∈ d, rd_entry0_sat_l(i,j,V) → ∀ x y u,
    rd_entry0_sat_l(i,x,g) → rd_entry0_sat_l(j,y,g) → rd_entry0_sat_l(d,u,g) → Sbc_decode_d(x,y,u)⟫

variable (e : Extensional M) (o : Bool) in
set_predicate Sbc_inputs_d / sbc_inputs_m (D V d b g) in M using e,o :=
  ⟪∀ i ∈ b, i ∉ D → Sbc_slot_d(V,d,g,i)⟫

def Sbc_reader_d (φ : Sb_src 3) (X A : M.Domain) (o : Bool) : Prop :=
  ∀ ⦃x y u⦄, M.mem x X → M.mem y X → M.mem u X →
    (φ.read A (fun i => [x,y,u].get i) ↔ Sbc_decode_d o x y u)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable {φ : Sb_src 3} {o : Bool}
variable (tr : M.TransitiveSet X) (hs : Spred_d I c X A R)
include tr hs

theoremₛ sbc_reader_l (o : Bool) : ∃ φ : Sb_src 3, Sbc_reader_d φ X A o := by
  let ψ := sbc_decode_m o (.bound 0 : Term 3) (.bound 1) (.bound 2)
  have hψ : ψ.IsDelta0 := sbc_decode_delta_l ..
  have cψ : ψ.FreeClosed := by simp -implicitDefEqProofs [ψ]
  obtain_dep ⟨p,read⟩ := pr_delta_src_l I k (.pure hψ) (pr_base_closed_l _ cψ)
  refine ⟨p,?_⟩
  intro x y u xx yx ux
  let N := smdl_structure_l I (R := R) hs.1.2.1
  let ρ : Env N 3 := ⟨fun j => [⟨x,xx⟩,⟨y,yx⟩,⟨u,ux⟩].get j,fun _ => ⟨x,xx⟩⟩
  have eq : (fun i => (ρ.bound i).val) = fun j => [x,y,u].get j := by
    funext j
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) j
  have val := read hs tr ρ
  rw [eq] at val
  exact val.trans ((pr_base_sat_l I k hs tr ρ ψ hψ).trans (sbc_decode_sat_l Z.1 o _ (.bound 0) (.bound 1) (.bound 2)))

variable (hw : M.IsOmega ω) (tu : M.TransitiveSet U) (wu : M.MemberSubset ω U)
    (sheet : Sbc_sheet_d k U C φ) (spec : Sbc_reader_d φ X A o)
    (dw : M.mem d ω) (slots : Sbc_slots_d b d V)
    (form : Sfm_d I ω m F) (fu : M.mem F U)
    (space : M.IsFunctionSpace I E ω X) (ge : M.mem g E)
include hw tu wu sheet spec dw slots form fu space ge

/-- 加入一个条件只改变未绑定槽的情形。 -/
theoremₛ Sbc_link_d.read_l (ib : M.mem i b) (link : Sbc_link_d k U C D V d m F i a r) :
    Ssat_d I X R E F m r g ↔ Ssat_d I X R E F m a g ∧ (¬ M.mem i D → Sbc_slot_d o V d g i) := by
  rcases link with ⟨hid,rfl⟩ | ⟨no,j,jd,ij,z,zm,hit,join⟩
  · exact ⟨fun h => ⟨h,fun bad => (bad hid).elim⟩,And.left⟩
  have ow := hw.isOrdinal k
  have iw := ow.transitive _ dw _ (slots.1 i ib)
  have jw := ow.transitive _ dw j jd
  have code := (sheet fu (wu _ (ow.transitive _ form.1 z zm)) (wu i iw) (wu j jw) (wu d dw)).mp hit
  obtain_dep ⟨H,ev⟩ := seval_exists_l I Z X R E F form.2.1.1
  have fn := (space g).mp ge
  obtain_dep ⟨x,xx,ix⟩ := fn.2.2 i iw
  obtain_dep ⟨y,yx,jy⟩ := fn.2.2 j jw
  obtain_dep ⟨u,ux,du⟩ := fn.2.2 d dw
  let vals : Fin 3 → M.Domain := fun h => [x,y,u].get h
  have pred := code.read_l I Z form hs tr space ge vals
    (Fin.cases ix (Fin.cases jy (Fin.cases du (fun l => l.elim0))))
  refine (sb_and_read_l I Z form ev ((sb_and0_read_l tu fu).mp join) ge).trans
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
    Ssat_d I X R E F m r g ↔ Ssat_d I X R E F m q g ∧ Sbc_inputs_d o D V d b g := by
  have line {i r} (h : Rd_entry_d i r H) : (Num_d 0 i ∧ r = q) ∨
      ∃ j, M.mem j i ∧ ∃ a, M.SuccessorOf i j ∧ Rd_entry_d j a H ∧ Sbc_link_d k U C D V d m F j a r := by
    obtain_dep ⟨z,tag,zh⟩ := h
    obtain_dep ⟨_,_,_,_,tag',body⟩ := trace z zh
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
    exact body.imp_right fun ⟨j,ji,a,_,h⟩ => ⟨j,ji,a,h⟩
  apply hw.induction (fun i => M.MemberSubset i b → ∀ u, Rd_entry_d i u H →
    (Ssat_d I X R E F m u g ↔ Ssat_d I X R E F m q g ∧ Sbc_inputs_d o D V d i g))
    ?_ ?_ ?_ b bw (fun _ h => h) r edge
  · obtainₛ B,read := ⟪i ∈ ω | i ⊆ b → ∀ u, rd_entry0_sat_l(i,u,H) →
      (Ssat_d(X,R,E,F,m,u,g) ↔ Ssat_d(X,R,E,F,m,q,g) ∧ Sbc_inputs_d[o] (D,V,d,i,g))⟫ using I
    exact ⟨B,read⟩
  · intro e empty _ u eu
    rcases line eu with ⟨_,rfl⟩ | ⟨i,ie,_⟩
    · exact ⟨fun h => ⟨h,fun i ie => (empty _ ie).elim⟩,And.left⟩
    · exact (empty _ ie).elim
  · intro i iw ih j ij jb u ju
    rcases line ju with ⟨empty,_⟩ | ⟨i',_,a,ij',ia,link⟩
    · exact (empty i ij.predecessor_mem).elim
    have eq := ij.predecessor_eq Z.1 (hw.members_areOrdinals k i iw) ij'
    subst i'
    have ib := jb i ij.predecessor_mem
    have old := ih ((hw.members_areOrdinals k _ bw).transitive _ ib) a ia
    rw [link.read_l Z tr hs hw tu wu sheet spec dw slots form fu space ge ib,old,and_assoc]
    refine and_congr_right fun _ => ⟨?_,fun h =>
      ⟨fun l li => h l ((ij l).mpr (.inl li)),h i ij.predecessor_mem⟩⟩
    rintro ⟨earlier,last⟩ l lj
    rcases (ij l).mp lj with li | eq
    · exact earlier l li
    · exact (Z.1.eq_of_same_members l i eq).symm ▸ last

end YesMetaZFC.SetTheory.InnerModel
