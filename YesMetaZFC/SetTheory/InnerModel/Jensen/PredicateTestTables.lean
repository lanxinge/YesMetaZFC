import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestSubroutine
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestLow
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestCoordinates

/-! # 严格低级的整张操作图与求值图

若 m 低于首次缺失级，m 级的基本操作在旧层上可截取。
若 m 的后继也严格低于首次缺失级，则 m 级统一求值图也可截取，
从而允许程序码和输入同时变化。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω A a X b Y θ κ V Q h L i x y : M.Domain}
variable {α β γ c D E U W C f g : M.Domain}
variable {B P p q r j u v w z ξ η : M.Domain}
variable {H R G t T : M.Domain}

variable {m n O S F : M.Domain}
variable (hw : M.IsOmega ω) (lev : Ja_value_d A η L)
  (oa : M.IsOrdinal α) (lx : Ja_value_d B α X) (sub : M.MemberSubset L X)
  (amen : Ra_closed_d P X) (well : M.IsSetCodedWellOrder I O X)
  (hs : Spred_d I c X P R) (d : Ra_degree_d k ω P X O η L n G H)
  (lim : M.IsLimitOrdinal η) (ht : Ra_height_d η L)
include hw lev oa lx sub amen well hs d lim ht

/-- 用一次二元测试判定图关系。取被截集合的传递包围，排除非序对。 -/
theoremₛ Ra_degree_d.graph_l (mn : M.mem m n) (h : Ra_grade_d k ω P X O m S T)
    (fn : M.IsSetFunctionFromTo I F X X) (prog : Ra_program_d k X S F) : Ra_closed_d F L := by
  obtain_dep ⟨p,px,run⟩ := prog
  have base := ja_base_l K oa lx hs.1.2.1
  have cl := (ja_value_closed_l K lim.1 lev).1
  obtain_dep ⟨v,vx,var⟩ := base.var_l k
  let φ := Formula.extensionalEq (.bound 0 : Term 2) (.bound 1)
  obtain_dep ⟨t,tx,read⟩ := h.binary_l Z hw oa lx amen well hs px vx (φ := φ)
    (.atom ..) (by simp [φ])
  refine ⟨cl,?_⟩
  intro a al W cut
  obtain_dep ⟨U,ul,tr,au⟩ := ja_transitive_enclosure_l Z lev al
  obtainₛ Q,sq := ⟪U ×ₖ U⟫
  obtainₛ D,table := ⟪w ∈ Q | Ra_pos_d(X,T,t,w)⟫
  have dl := d.product_l Z hw lev oa lx sub amen well hs lim ht ul ul sq mn h
    (show Ra_test_d X T Q D from ⟨t,tx,table⟩)
  have ux := ja_value_trans_l K lx U (sub U ul)
  have pair {i j w} (iu : M.mem i U) (ju : M.mem j U) (ij : KPair_d M w i j) :
      M.mem w D ↔ M.mem w F := by
    obtain_dep ⟨y,_,iy⟩ := fn.2.2 i (ux i iu)
    have hit : Ra_pos_d X T t w ↔ y = j := (read ij (run i y iy) (var (ux j ju))).trans
      (Formula.satisfies_extensionalEq_iff_eq Z.1 _ _ _)
    rw [table,and_iff_right ((sq w).mpr ⟨i,iu,j,ju,ij⟩),hit]
    exact ⟨fun eq => by
      subst j
      obtain ⟨z,tag,zf⟩ := iy
      exact I.unique tag ij ▸ zf,fun wf => fn.1.2 i y j iy ⟨w,ij,wf⟩⟩
  have eq w (wa : M.mem w a) : M.mem w F ↔ M.mem w D := by
    constructor
    · intro wf
      obtain_dep ⟨i,j,ij⟩ := fn.1.1 w wf
      obtain ⟨iu,ju⟩ := ij.mem_l M tr (tr a au w wa)
      exact (pair iu ju ij).mpr wf
    · intro wd
      obtain_dep ⟨i,iu,j,ju,ij⟩ := (sq w).mp ((table w).mp wd).1
      exact (pair iu ju ij).mp wd
  obtain_dep ⟨E,el,diff⟩ := cl.exists_l k .diff al dl al
  refine cl .diff a E a al el al W (fun w => ?_)
  refine (ra_cut_iff_l.mp cut w).trans (and_congr_right fun wa => (eq w wa).trans ?_)
  exact ⟨fun wd we => ((diff w).mp we).2 wd,fun ne => Classical.byContradiction fun no =>
    ne ((diff w).mpr ⟨wa,no⟩)⟩

theoremₛ Ra_degree_d.operation_l (mn : M.mem m n) (h : Ra_grade_d k ω P X O m S T) :
    Ra_closed_d S L := by
  have base := ja_base_l K oa lx hs.1.2.1
  balance [d.graph_l, h.functions_l.1, ra_call_program_l]

/-- 由中间一级调用更低级的统一求值程序。 -/
theoremₛ Ra_degree_d.evaluation_l {l J Q} (ln : M.mem l n) (ml : M.mem m l)
    (g : Ra_grade_d k ω P X O l J Q) (h : Ra_grade_d k ω P X O m S T) : Ra_closed_d T L := by
  have base := ja_base_l K oa lx hs.1.2.1
  exact d.graph_l Z hw lev oa lx sub amen well hs lim ht ln g h.functions_l.2 (h.evaluator_l Z hw base g ml)

end YesMetaZFC.SetTheory.InnerModel
