import YesMetaZFC.SetTheory.Descriptive.Coding.RootedCollapse
import YesMetaZFC.SetTheory.Ord.Code.NaturalBound

/-! # 同一严格成员图的规范带根实码 -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
/-- 对角线记录载体，严格边记录成员。其余所有位由二值规则固定为零。 -/
set_predicate Rc_bits_d / rc_bits_m (ω D R b) in M using I, (Extensional M) :=
  ⟪bc_binary_sat_l(ω,b) ∧ ∀ k,
    (∃ v, KP.succ0_sat_l(v,k) ∧ rd_entry0_sat_l(k,v,b)) ↔ k ∈ ω ∧
      (∃ i ∈ D, ∃ j ∈ D, oc_pair_sat_l(i,j,k) ∧
        (Formula.satisfies_extensionalEq_iff_eq(i,j) ∨ rd_entry0_sat_l(i,j,R)))⟫

variable (z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP z)

/-- 实际分离得到含对角线的关系，再用已有自然数关系编码同时读取全部位。 -/
theorem rc_bits_exists_l {ω D R : M.Domain} (hw : M.IsOmega ω) (sub : M.MemberSubset D ω)
    (rel : M.IsSetRelationOn I R D) (irr : ∀ i, ¬ Rd_entry_d i i R) :
    ∃ b, Rc_bits_d I ω D R b ∧ Wo_read_d I ω b D R := by
  let ρ : Env M 1 := ⟨fun _ => R,fun _ => R⟩
  let φ : BinarySchema 1 := {
    code := closedₛ .disj (Formula.extensionalEq (.bound 1) .newest) (rd_entry0_m (.bound 1) .newest (.bound 2)) }
  have sat i j : φ.denote ρ i j ↔ i = j ∨ Rd_entry_d i j R := by
    simp only [φ,schema_eval,Formula.satisfies_disj_iff,
      Formula.satisfies_extensionalEq_iff_eq z.1,rd_entry0_sat_l z.1]
    rfl
  obtain ⟨U,ur,graph⟩ := ZF.exists_setRelationOn_of_denote z I φ ρ D
  have edges i j := (graph i j).trans (and_congr_right fun _ => and_congr_right fun _ => sat i j)
  have un : M.IsSetRelationOn I U ω := ⟨ur.1,fun i j ij =>
    ⟨sub i (ur.2 i j ij).1,sub j (ur.2 i j ij).2⟩⟩
  obtain ⟨b,bin,read,rows⟩ := bc_edges_encode_l z hw un
  have bits : Rc_bits_d I ω D R b := by
    refine ⟨bin,fun k => (rows k).trans (and_congr_right fun _ => ⟨?_,?_⟩)⟩
    · rintro ⟨i,_,j,_,pair,ij⟩
      obtain ⟨id,jd,h⟩ := (edges i j).mp ij
      exact ⟨i,id,j,jd,pair,h⟩
    · rintro ⟨i,id,j,jd,pair,h⟩
      exact ⟨i,sub i id,j,sub j jd,pair,(edges i j).mpr ⟨id,jd,h⟩⟩
  refine ⟨b,bits,U,un,read,fun i => ⟨?_,?_⟩,rel.1,fun i j => ⟨?_,?_⟩⟩
  · intro iD
    exact (edges i i).mpr ⟨iD,iD,.inl rfl⟩
  · exact fun h => ((edges _ _).mp h).1
  · intro ij
    obtain ⟨id,jd⟩ := rel.2 i j ij
    exact ⟨id,jd,fun eq => irr j (eq ▸ ij),(edges i j).mpr ⟨id,jd,.inr ij⟩⟩
  · rintro ⟨_,_,ne,ij⟩
    exact ((edges i j).mp ij).2.2.elim (fun e => (ne e).elim) id

/-- 控制输出前缀只需比较以该长度以下的点为源的边。 -/
theorem Rc_bits_d.prefix_l {ω D R R' b b' d : M.Domain} (hw : M.IsOmega ω)
    (dw : M.mem d ω) (sub : M.MemberSubset D ω) (h : Rc_bits_d I ω D R b)
    (h' : Rc_bits_d I ω D R' b')
    (agree : ∀ i, M.mem i d → ∀ j, Rd_entry_d i j R ↔ Rd_entry_d i j R') :
    ∀ k, M.mem k d → ∀ v, Rd_entry_d k v b ↔ Rd_entry_d k v b' := by
  let kp := ZF.modelsKP z
  have ord := hw.isOrdinal kp
  intro k kd
  apply h.1.row_iff_l kp h'.1
  refine (h.2 k).trans ((and_congr_right fun _ => ?_).trans (h'.2 k).symm)
  refine exists_congr fun i => and_congr_right fun id => exists_congr fun j => and_congr_right fun jd =>
    and_congr_right fun pair => or_congr_right ?_
  exact agree i (ordinal_down_l kp (ord.mem (sub i id)) (ord.mem dw)
    (oc_pair_left_bound_l I z hw (sub i id) (sub j jd) pair) kd) j

end YesMetaZFC.SetTheory.Descriptive
