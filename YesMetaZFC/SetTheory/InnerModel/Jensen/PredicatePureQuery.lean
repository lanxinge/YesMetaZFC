import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicatePureHierarchy
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaQuery
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestBoolean
open scoped YesMetaZFC.Tactic.Slim

/-! # 固定矩阵的统一理论列

以一条长度为一、首项为零的序数列占住更新槽。输入是表的首坐标，
参数来自默认值。故同一个列号可跨不同的非空序数域和不同的参数使用。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}

defₛ Rth_query_d (l : M.Models KP) (ω c X t : M.Domain) (Φ : M.Domain → M.Domain → Prop) : Prop :=
  ∀ ⦃a p z x⦄, M.IsOrdinal a → M.MemberSubset a X → M.mem p X → KPair_d M z x t →
    (Ra_mc_row_d l ω c X a p z ↔ M.mem x a ∧ Φ x p)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable {Φ : M.Domain → M.Domain → Prop}

/-- 统一查询列由一个自然数和唯一的零赋值组成。
在不允许另带集合常量的公式中，只需记住这个自然数。 -/
def Rth_label_d (X j t : M.Domain) : Prop :=
  ∃ s, M.mem s X ∧ ∃ z, M.mem z X ∧ Num_d 0 z ∧ KPair_d M t j s ∧
    Rd_entry_d z z s ∧ ∀ w, M.mem w s → KPair_d M w z z

/-- 列的编号和零赋值只取决于矩阵。先固定它们，再任取带谓词的载体，
所以在两边解释同一个公式时可使用同一列。 -/
theoremₛ rth_uniform_l (hw : M.IsOmega ω) {φ : Formula 1 2}
    (pr : Pr_sigma1_d φ) (hc : φ.FreeClosed) :
    ∃ t j, M.mem j ω ∧
      (∃ b s, M.mem b ω ∧ M.IsSetFunctionFromTo I s b ω ∧ KPair_d M t j s) ∧
      ∀ {X A c R}, M.TransitiveSet X → Rd_closed_d X → M.MemberSubset ω X →
      ∀ hs : Spred_d I c X A R, M.mem t X ∧ Rth_label_d X j t ∧
        ∀ {Φ : M.Domain → M.Domain → Prop},
          (∀ ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 2,
            Formula.satisfies ρ φ ↔ Φ (ρ.bound 0).val (ρ.bound 1).val) →
          Rth_query_d k ω c X t Φ := by
  haveₛ⟨a,n,F,r,v,ha,num,compile⟩ := pr_s1_code_l I Z hw pr hc
  haveₛ⟨z,code⟩ := sc_num_exists_l I Z hw ha.1
  haveₛ zw := sc_num_natural_l via []
  have iw := num_mem_l Z.1 hw (num 0)
  have bw := num_mem_l Z.1 hw (num 1)
  haveₛ⟨j,idx⟩ := oc_pair_exists_l I Z (hw.members_areOrdinals k z zw) (hw.members_areOrdinals k _ iw)
  haveₛ jw := oc_pair_natural_l via []
  obtainₛ s,fn,cs := ⟪(v 1) ↦ (v 0)⟫ using I via iw
  haveₛ⟨t,key⟩ := I.total j s
  refine ⟨t,j,jw,⟨_,s,bw,fn,key⟩,?_⟩
  intro X A c R tr cl wx hs
  have ix := wx _ iw
  have sx := rd_finite_seq_mem_l Z hw cl ix bw (fn.mono_target_l I wx)
  have tx := cl .opair j s j (wx _ jw) sx (wx _ jw) t (rd_opair_value_l Z.1 key)
  have first := num_lt_l Z.1 (num 0) (num 1) (by decide)
  refine ⟨tx,⟨s,sx,v 0,ix,num 0,key,(cs _ _).mpr ⟨first,rfl⟩,?_⟩,?_⟩
  · intro w ws
    haveₛ⟨i,x,tag⟩ := fn.1.1 w ws
    haveₛ⟨ib,rfl⟩ := (cs i x).mp ⟨w,tag,ws⟩
    haveₛ⟨o,empty,succ⟩ := num 1
    have eq := Z.1.eq_of_same_members i o ((succ i).mp ib |>.resolve_left (empty _))
    exact eq.trans (num_unique_l Z.1 empty (num 0)) ▸ tag
  intro Φ spec α p w x oa sub px pair
  by_cases xa : M.mem x α
  · have low := oa.empty_mem_of_nonempty k ⟨x,xa⟩ (num 0)
    have sn : M.IsSetFunctionFromTo I s (v 1) α :=
      ⟨fn.1,fn.2.1,fun i h => ⟨v 0,low,(cs i _).mpr ⟨h,rfl⟩⟩⟩
    haveₛ⟨Q,tab⟩ := ra_mc_exists_l Z (c := c) (C := X) (ρ := α) (p := p) hw
    have row : Ra_mc_row_d k ω c X α p w ↔ Rd_entry_d x t Q := by
      rw [← tab w]
      exact ⟨fun h => ⟨w,pair,h⟩,fun ⟨u,tag,h⟩ => I.unique tag pair ▸ h⟩
    let N := smdl_structure_l I (R := R) hs.1.2.1
    let ρ : Env N 1 := ⟨fun _ => ⟨p,px⟩,fun _ => ⟨p,px⟩⟩
    have read := compile.default_read_l Z hw hs tr px ha.1 num (num 1) (fn.mono_target_l I wx) ρ
      (fun i : Fin 0 => i.elim0) rfl ⟨x,sub x xa⟩
    exact row.trans ((tab.section_l Z hw key bw sn iw idx code ha).trans
      (and_congr_right fun _ => read.trans (spec _)))
  · refine iff_of_false ?_ (fun h => xa h.1)
    rintro ⟨x',t',_,_,tag,_,h,_⟩
    exact xa ((kpair_injective_l M tag pair).1 ▸ h)

theoremₛ rth_numbered_l (hw : M.IsOmega ω) (tr : M.TransitiveSet X) (cl : Rd_closed_d X)
    (wx : M.MemberSubset ω X) (hs : Spred_d I c X A R) {φ}
    (pr : Pr_sigma1_d φ) (hc : φ.FreeClosed)
    (spec : ∀ ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 2,
      Formula.satisfies ρ φ ↔ Φ (ρ.bound 0).val (ρ.bound 1).val) :
    ∃ t j, M.mem t X ∧ M.mem j ω ∧ Rth_label_d X j t ∧ Rth_query_d k ω c X t Φ := by
  haveₛ⟨t,j,jw,_,all⟩ := rth_uniform_l Z hw pr hc
  haveₛ⟨tx,label,read⟩ := all tr cl wx hs
  exact ⟨t,j,tx,jw,label,read spec⟩

theoremₛ rth_query_l (hw : M.IsOmega ω) (tr : M.TransitiveSet X) (cl : Rd_closed_d X)
    (wx : M.MemberSubset ω X) (hs : Spred_d I c X A R) {φ}
    (pr : Pr_sigma1_d φ) (hc : φ.FreeClosed)
    (spec : ∀ ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 2,
      Formula.satisfies ρ φ ↔ Φ (ρ.bound 0).val (ρ.bound 1).val) :
    ∃ t, M.mem t X ∧ Rth_query_d k ω c X t Φ := by
  haveₛ⟨t,_,tx,_,_,query⟩ := rth_numbered_l Z hw tr cl wx hs pr hc spec
  exact ⟨t,tx,query⟩

theoremₛ Rth_query_d.base_l {l} (query : Rth_query_d l ω c X t Φ)
    (base : Rth_base_d l ω c X θ D) (tab : Rth_at_d D a p Q)
    (oa : M.IsOrdinal a) (sub : M.MemberSubset a X) :
    Rd_entry_d x t Q ↔ M.mem x a ∧ Φ x p := by
  obtain ⟨_,px,_,read⟩ := base.read_l.mp tab
  constructor
  · rintro ⟨z,tag,zq⟩
    exact (query oa sub px tag).mp ((read z).mp zq)
  · intro h
    haveₛ⟨z,tag⟩ := (kp_pair_l l).total x t
    exact ⟨z,tag,(read z).mpr ((query oa sub px tag).mpr h)⟩

theoremₛ Rd_quad_d.closed_l (l cl)
    (px : M.mem p X) (bx : M.mem b X) (qx : M.mem q X) (tx : M.mem T X)
    (code : Rd_quad_d u p b q T) : M.mem u X := by
  balance [cl, rd_opair_value_l, l.1, rd_triple_value_l] via [code]

/-- 高一级的列只作一次正的整表查询。缺表和一条阴性答案严格区分。 -/
theoremₛ Rth_query_d.next_l {l} (query cl) (rx : M.MemberSubset ρ X)
    (next : Rth_next_d l ω c X θ D ρ G) (tab : Rth_at_d G a p Q)
    (oa sub) :
    Rd_entry_d x t Q ↔ M.mem x a ∧ ∃ b, M.mem b ρ ∧ ∃ q, M.mem q X ∧ ∃ T, M.mem T X ∧
      Rth_at_d D b q T ∧ ∃ u, Rd_quad_d u p b q T ∧ Φ x u := by
  obtain ⟨_,px,_,read⟩ := next.read_l.mp tab
  constructor
  · rintro ⟨z,tag,zq⟩
    haveₛ⟨b,br,q,qx,T,tx,hit,u,code,row⟩ := (read z).mp zq
    obtain ⟨xa,yes⟩ := (query oa sub (code.closed_l l cl px (rx _ br) qx tx) tag).mp row
    balance via []
  · rintro ⟨xa,b,br,q,qx,T,tx,hit,u,code,yes⟩
    haveₛ⟨z,tag⟩ := (kp_pair_l l).total x t
    exact ⟨z,tag,(read z).mpr ⟨b,br,q,qx,T,tx,hit,u,code,
      (query oa sub (code.closed_l l cl px (rx _ br) qx tx) tag).mpr ⟨xa,yes⟩⟩⟩

end YesMetaZFC.SetTheory.InnerModel
