import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureClosedImage

/-! # 沿整条迭代历史保持初段复制的满性
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {D Y B X U α L₀ Q₀ G₀ K₀ V₀ L Q G K V J init z : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "kp" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 极限模型的任一元素都是某个更早阶段元素的投影。 -/
theoremₛ Dj_history_d.lift_l {j y b T W d S}
    (h : Dj_history_d k D X U α L Q G K V) (lim : M.IsLimitOrdinal j)
    (sj : Dj_at_d Q K V j b T W d S) (yt : M.mem y T) :
    ∃ i f x, M.mem i j ∧ It_map_d G i j f ∧ Rd_entry_d x y f := by
  have hj := (h.index_domain j).mpr ⟨b, sj.1⟩
  have sub := h.diagram.order.ordinal.transitive j hj
  obtain_dep ⟨_, q, _, _, _, P, pref, access, _, legs⟩ := h.limit_access_l Z hj lim sj
  have old := h.prefix_l lim.1 sub pref
  obtain_dep ⟨a, aj⟩ := lim.2.1
  obtain_dep ⟨g, ag⟩ := h.map_l (sub a aj) hj (.inr aj)
  obtain_dep ⟨c, A, R, ac, sm⟩ := old.diagram.model_l aj
  obtain_dep ⟨_, _, B, _, _, src⟩ := old.measured_l ac sm
  let u : Dj_lim_node_m I q P := ⟨a, c, A, B, R, g, ac, (legs a g).mpr ⟨aj, ag⟩, src.2⟩
  obtain_dep ⟨r, _, x, _, _, _, xy⟩ := access.lift u y yt
  have ig := (legs r.index r.map).mp r.map_in
  exact ⟨r.index, r.map, x, ig.1, ig.2, xy⟩

variable (ext : Extensional M) in
private set_predicate Dj_copy_onto_d / dj_copy_onto_m (G J z Y i) in M using ext :=
  ⟪∀ f T q, It_map_d(G,z,i,f) → rd_entry0_sat_l(Y,T,f) → rd_entry0_sat_l(i,q,J) →
    ∀ y ∈ T, ∃ x, rd_entry0_sat_l(x,y,q)⟫

namespace Dj_copy_record_d
variable (s : Dj_history_d k D Y B α L₀ Q₀ G₀ K₀ V₀)
  (h : Dj_history_d k D X U α L Q G K V)
  (rec : Dj_copy_record_d k α Q₀ G₀ K₀ V₀ Q G K V init J)
  (hz : M.mem z α) (zero : ∀ x, ¬ M.mem x z) (yx : M.mem Y X) (tr : M.TransitiveSet Y)
  (inc : ∀ x y, Rd_entry_d x y init ↔ M.mem x Y ∧ x = y)
include s h rec hz zero yx tr inc

/-- 后继处利用短函数封闭性替换超幂代表，极限处只需沿交换方块抬升一条边。 -/
theoremₛ covers_l (closed : Dj_low_closed_d D Y X) :
    ∀ i f T q, It_map_d G z i f → Rd_entry_d Y T f → Rd_entry_d i q J →
      ∀ y, M.mem y T → ∃ x, Rd_entry_d x y q := by
  let o := h.diagram.order.ordinal
  have sd := (dj_copy_check_iff_l Z s h).mp rec.1
  obtain_dep ⟨d₀, X₀, U₀, d', S', root⟩ := h.at_l hz
  obtain ⟨rfl, rfl, rfl⟩ := h.root z d₀ X₀ U₀ d' S' zero root
  let φ : UnarySchema 4 := ⟨closedₛ dj_copy_onto_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest⟩
  let ρ : Env M 4 := ⟨fun i => [G,J,z,Y].get i, fun _ => Y⟩
  have sat i : φ.denote ρ i ↔ Dj_copy_onto_d G J z Y i := readₛ dj_copy_onto_sat_l Z.1 ..
  intro i
  apply (sat i).mp (ZF.mem_ind_l M Z I φ ρ ?_ i)
  intro j ih
  apply (sat j).mpr
  intro f T q zf yt jq
  have hj := (sd.domain j).mpr ⟨q, jq⟩
  rcases js_ordinal_cases_l Z.1 (o.mem hj) with emp | ⟨i, ij, sc⟩ | lim
  · have eq := Z.1.eq_of_same_members z j (fun x => iff_of_false (zero x) (emp x))
    subst j
    have e := h.diagram.identity z f zf Y T yt
    have ei := rec.2.1 z q jq zero
    subst T q
    exact fun y hy => ⟨y, (inc y y).mpr ⟨hy, rfl⟩⟩
  · obtain_dep ⟨p, ip⟩ := (sd.domain i).mp (o.transitive j hj i ij)
    obtain_dep ⟨a, A, W, c, R, b, H, P, d, S, A', H', si, ti, _, ⟨e, R', je, sm⟩, copy⟩ :=
      rec.2.2.1 i j p q ip jq sc
    obtain_dep ⟨b', P', _, tj, _, _⟩ := h.measured_l je ((smdl0_iff_l k).mp sm)
    obtain_dep ⟨g, ig, next⟩ := h.successor i j b H P d S b' H' P' e R' sc ti tj
    obtain_dep ⟨u, C, zu, yc, _, ct⟩ := h.factor_l Z hz zero yx tr ig zf yt
    obtain ⟨eq, ab, fixed⟩ := rec.identify_l Z s h hz zero yx tr inc si ti zu yc ip
      ((sat i).mp (ih i ij) u C p zu yc ip)
    subst C b
    have ah := (h.arrow_function_l zu root ti).output_mem_of_pairMember yc
    exact copy.covers_l Z (h.stages i a H P d S ti).1 ah (s.stages i a A W c R si).1.index
      (h.low_closed_l Z root ti zu yc closed) fixed next ct
  · intro y hy
    obtain_dep ⟨b, H, P, d, S, tj⟩ := h.at_l hj
    obtain_dep ⟨_, _, lh⟩ := (h.stages j b H P d S tj).1.level
    have th := (h.arrow_function_l zf root tj).output_mem_of_pairMember yt
    obtain_dep ⟨i, g, v, ij, ig, vy⟩ := h.lift_l Z lim tj (ja_value_trans_l kp lh T th y hy)
    have hi := o.transitive j hj i ij
    obtain_dep ⟨p, ip⟩ := (sd.domain i).mp hi
    obtain_dep ⟨u, C, zu, yc, _, ct⟩ := h.factor_l Z hz zero yx tr ig zf yt
    obtain_dep ⟨x, xv⟩ := (sat i).mp (ih i ij) u C p zu yc ip v ((h.mem_iff_l ig vy ct).mpr hy)
    obtain_dep ⟨a, A, W, c, R, si⟩ := s.at_l hi
    obtain_dep ⟨a', A', W', c', R', sj⟩ := s.at_l hj
    obtain_dep ⟨_, _, _, ic, sm⟩ := h.diagram.model_l hi
    obtain_dep ⟨t, it⟩ := s.map_l hi hj (.inr ij)
    obtain_dep ⟨_, B₀, src⟩ := s.stages i a A W c R si
    obtain_dep ⟨_, _, _, _, _, dst⟩ := h.measured_l ic sm
    have m := sd.stages i p c A B₀ R _ _ _ _ ip si.2.2.1 ic src.2 dst.2
    obtain_dep ⟨w, _, xw⟩ := (s.arrow_function_l it si sj).2.2 x (m.inject.1.input_mem_of_pairMember xv)
    exact ⟨w, sd.square i j p q t g ip jq it ig x v w y xv xw vy⟩

end Dj_copy_record_d

end YesMetaZFC.SetTheory.InnerModel
