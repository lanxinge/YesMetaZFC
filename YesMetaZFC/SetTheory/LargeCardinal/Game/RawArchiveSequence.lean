import YesMetaZFC.SetTheory.LargeCardinal.Game.RawArchiveEdge
import YesMetaZFC.SetTheory.LargeCardinal.Game.RestartLinkSyntax
import YesMetaZFC.SetTheory.LargeCardinal.Game.RawIterationUnion
import YesMetaZFC.SetTheory.LargeCardinal.Game.RawArchiveImage
import YesMetaZFC.SetTheory.LargeCardinal.Game.RawArchiveSyntax
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Branch
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.FrameBranch
import YesMetaZFC.SetTheory.LargeCardinal.Game.EvenTrace
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.FrameStage
import YesMetaZFC.SetTheory.LargeCardinal.Game.ArchiveChain

/-! # 同一锥目标中的原继续边

五个原边像沿新锥腿进入目标，再由交换律和旧锥腿的函数性识别为旧节点坐标。
完整继续方程因此给出相同的树、长度后继、三图包含和恢复图的精确单点追加。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 两端目标向量均按长度、树、实数图、标签图、恢复图排列。 -/
theoremₛ Tg_raw_archive_step_d.image_l {ω d N W j p q}
    {s t} {v w}
    (step : Tg_raw_archive_step_d I s t j) (hw : M.IsOmega ω)
    (model : Smdl_d I t.c t.X t.R) (target : Smem_d I d N W) (nt : M.TransitiveSet N)
    (edge : M.IsSetFunctionFromTo I j s.X t.X) (left : M.IsSetFunction I p)
    (right : Smap_d I ω t.c d t.X N q)
    (square : ∀ x y z, Rd_entry_d x y j → Rd_entry_d y z q → Rd_entry_d x z p)
    (cv : Tg_saved_code_d s.X s.R s.w s.U s.q v)
    (cw : Tg_saved_code_d t.X t.R t.w t.U t.q w)
    (a b : Fin 5 → M.Domain)
    (ia : ∀ i, Rd_entry_d (v ([22,19,40,41,42].get i)) (a i) p)
    (ib : ∀ i, Rd_entry_d (w ([22,19,40,41,42].get i)) (b i) q) :
    a 1 = b 1 ∧ M.SuccessorOf (b 0) (a 0) ∧
    (∀ i : Fin 3, M.MemberSubset (a ([2,3,4].get i)) (b ([2,3,4].get i))) ∧
    ∃ x, Rd_entry_d (a 0) x (b 4) ∧ ∀ r, M.mem r (b 4) ↔ M.mem r (a 4) ∨ KPair_d M r (a 0) x := by
  obtain_dep ⟨v',w',cv',cw',u,images,link⟩ := step
  have ev : v' = v := funext fun i => congrFun (cv'.inj_l I hZF.1 cv) i.succ.succ
  subst v'
  have ew : w' = w := funext fun i => congrFun (cw'.inj_l I hZF.1 cw) i.succ.succ
  subst w'
  let a' : Fin 5 → M.Domain := fun i => [a 1,a 0,a 2,a 3,a 4].get i
  have old : ∀ i, Rd_entry_d (v ([19,22,40,41,42].get i)) (a' i) p :=
    Fin.cases (ia 1) (Fin.cases (ia 0) (Fin.cases (ia 2) (Fin.cases (ia 3)
      (Fin.cases (ia 4) (fun i => Fin.elim0 i)))))
  have moved i : Rd_entry_d (u i) (a' i) q := by
    obtain_dep ⟨y,_,hy⟩ := right.1.1.2.2 (u i) (edge.output_mem_of_pairMember (images i))
    have eq := left.2 _ y (a' i) (square _ _ _ (images i) hy) (old i)
    exact eq ▸ hy
  obtain_dep ⟨name,succ,real,labels,x,entry,graph⟩ :=
    link.image_l hZF hw model target nt right a' b moved ib
  have recovery : M.MemberSubset (a 4) (b 4) := fun r hr => (graph r).mpr (Or.inl hr)
  exact_pack ⟨name,succ,Fin.cases real (Fin.cases labels (Fin.cases recovery (fun i => Fin.elim0 i))),x,entry,graph⟩

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 原档案索引与真实新增节点的严格次序

第m份档案的节点就是第m轮开始时的原树长。较早档案已经进入较晚轮的实际有限档案，
故其节点严格较小；同一树节点因此只能对应同一档案索引及同一行码。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
variable {ω c o X₀ R₀ γ₀ D₀ C₀ S₀ A₀ A X K r a f H : M.Domain}

theoremₛ Tg_raw_iteration_run_d.archive_stage_l
    (h : Tg_raw_iteration_run_d hZF ω c o X₀ R₀ γ₀ D₀ C₀ S₀ A₀ A X K r a f H)
    {U} (u : Tg_raw_iteration_union_d hZF ω c o X₀ R₀ γ₀ D₀ C₀ H U)
    {m p s} (row : Tg_raw_archive_row_d M.Domain) (v : Fin 66 → M.Domain)
    (entry : Rd_entry_d m p (U 5)) (tuple : Rt_tuple_d row.values_d p)
    (hs : Rd_entry_d m s H) (code : Rt_tuple_d v s) : row.i = v 6 := by
  have hm := (u.archive.2.2 m).mpr ⟨p,entry⟩
  obtain_dep ⟨j,succ,hj⟩ := u.tree.omega.1.2 m hm
  obtain_dep ⟨t,_,ht⟩ := h.recursion.1.2.1 j hj
  obtain_dep ⟨_,_,v',w,ps,pt,next⟩ := h.steps m j s t succ hs ht
  have eq : v' = v := rt_tuple_inj_l ps code
  subst v'
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,new,q,index,pack,_,entries⟩ := next
  have added : Rd_entry_d (v 18) q (w 13) := (entries (v 18) q).mpr (Or.inr ⟨rfl,rfl⟩)
  have number : v 18 = m := (h.rows m s hs).2.read_l v code
  have global : Rd_entry_d m q (U 5) := by
    obtain_dep ⟨b,pair,hb⟩ := added
    exact number ▸ (show Rd_entry_d (v 18) q (U 5) from ⟨b,pair,(u.columns 5 b).mpr ⟨w,j,t,ht,pt,hb⟩⟩)
  have eq := u.archive.2.1.2 m q p global entry
  subst q
  have eq := Tg_raw_archive_row_d.eq_l (rt_tuple_inj_l pack tuple)
  subst new
  exact index

theoremₛ Tg_raw_iteration_run_d.archive_order_l
    (h)
    .. (u)
    {m n p q} (left right : Tg_raw_archive_row_d M.Domain)
    (hp : Rd_entry_d m p (U 5)) (hq : Rd_entry_d n q (U 5))
    (cp : Rt_tuple_d left.values_d p) (cq : Rt_tuple_d right.values_d q) (mn : M.mem m n) : M.mem left.i right.i := by
  have hn := (u.archive.2.2 n).mpr ⟨q,hq⟩
  obtain_dep ⟨s,_,hs⟩ := h.recursion.1.2.1 n hn
  obtain_dep ⟨v,code,state⟩ := (h.rows n s hs).1
  have number : v 18 = n := (h.rows n s hs).2.read_l v code
  obtain_dep ⟨p',entry⟩ := (state.request.sequence.2.2 m).mp (number.symm ▸ mn)
  have global : Rd_entry_d m p' (U 5) := by
    obtain_dep ⟨b,pair,hb⟩ := entry
    exact ⟨b,pair,(u.columns 5 b).mpr ⟨v,n,s,hs,code,hb⟩⟩
  have eq := u.archive.2.1.2 m p' p global hp
  subst p'
  have links := state.request.links m p left entry cp
  have bound : M.mem left.i (v 6) := (state.successor left.i).mpr (Or.inl links.1)
  exact (h.archive_stage_l hZF u right v hq cq hs code).symm ▸ bound

/-- 同一原节点唯一确定原档案索引和完整外部行码。 -/
theoremₛ Tg_raw_iteration_run_d.archive_unique_l
    (h)
    .. (u)
    {m n p q} (left right hp hq cp cq) (eq : left.i = right.i) : m = n ∧ p = q := by
  have hm := (u.archive.2.2 m).mpr ⟨p,hp⟩
  have hn := (u.archive.2.2 n).mpr ⟨q,hq⟩
  rcases (u.tree.omega.isOrdinal (ZF.modelsKP hZF)).wellOrder.linear.compare m hm n hn with same | mn | nm
  · have same := hZF.1.eq_of_same_members m n same
    subst n
    exact ⟨rfl,u.archive.2.1.2 m p q hp hq⟩
  · exact (KP.mem_irrefl_d (ZF.modelsKP hZF) right.i (eq ▸ h.archive_order_l hZF u left right hp hq cp cq mn)).elim
  · exact (KP.mem_irrefl_d (ZF.modelsKP hZF) left.i (eq.symm ▸ h.archive_order_l hZF u right left hq hp cq cp nm)).elim

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 同一原档案五坐标像的完整一阶公式

一次量化十一项原行、五十四项原存档、行码及锥腿。公式保留原档案索引、
节点、完整存档与五个实际像，供背景替换收集指定分支中的真实节点列。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

set_predicate Tg_raw_archive_image_native_d / tg_raw_archive_image_m (D P m i v:5) in M satisfies tg_raw_archive_image_read_l :=
  ⟪∃ q : 67, esp_entry(m, q[65] , D) ∧ rt_tuple_sat_l(selectₛ(q, fun (i : Fin 11) => i.castAdd 56) , q[65]) ∧ esp_eq(q[0] , i) ∧
    tg_saved_code_sat_l(q[2] , q[3] , q[4] , q[8] , q[9] , selectₛ(q, fun (i : Fin 54) => Fin.natAdd 11 (i.castAdd 2))) ∧ esp_entry(i, q[66] , P) ∧
    ⋀ᶠ a : 5, esp_entry(q[⌜Fin.natAdd 11 (([22,19,40,41,42].get a : Fin 54).castAdd 2)⌝ₛ] , v[a] , q[66])⟫

@[simp] theoremₛ tg_raw_archive_image_closed_l {d} (D P m i : Term d) (v : Fin 5 → Term d)
    (hD : D.freeSupport = []) (hP : P.freeSupport = []) (hm : m.freeSupport = [])
    (hi : i.freeSupport = []) (hv : ∀ a, (v a).freeSupport = []) : (tg_raw_archive_image_m D P m i v).FreeClosed := by
  simp -implicitDefEqProofs [hD, hP, hm, hi, hv]

theoremₛ tg_raw_archive_image_sat_l (hE : Extensional M) .. (ρ : Env M d)
    (D P m i v) :
    Formula.satisfies ρ (tg_raw_archive_image_m D P m i v) ↔
      Tg_raw_archive_image_d (D.eval ρ) (P.eval ρ) (m.eval ρ) (i.eval ρ) (fun a => (v a).eval ρ) := by
  rw [tg_raw_archive_image_read_l hE]
  constructor
  · rintro ⟨u,entry,pack,index,code,leg,images⟩
    refine_pack ⟨u 65,Tg_raw_archive_row_d.from_values_d (fun k => u (k.castAdd 56)),entry,?_,index,
      (fun k => u (Fin.natAdd 11 (k.castAdd 2))),code,u 66,leg,images⟩
    exact Eq.mpr (congrArg (fun w => Rt_tuple_d (M := M) w (u 65)) (Tg_raw_archive_row_d.values_from_l _)) pack
  · rintro ⟨r,row,entry,pack,index,w,code,j,leg,images⟩
    let tail : Fin 56 → M.Domain := Fin.addCases (m := 54) (n := 2) (motive := fun _ => M.Domain)
      w (fun k : Fin 2 => [r,j].get k)
    let u : Fin 67 → M.Domain := Fin.addCases (m := 11) (n := 56) (motive := fun _ => M.Domain) row.values_d tail
    have rs : (fun k : Fin 11 => u (k.castAdd 56)) = row.values_d :=
      funext (fun k => Fin.addCases_left (m := 11) (n := 56) (motive := fun _ => M.Domain)
        (left := row.values_d) (right := tail) k)
    have ws : (fun k : Fin 54 => u (Fin.natAdd 11 (k.castAdd 2))) = w := by
      funext k
      simp only [u,tail,Fin.addCases_right,Fin.addCases_left]
    refine_pack ⟨u,entry,?_,index,?_,leg,?_⟩
    · exact Eq.mpr (congrArg (fun v => Rt_tuple_d v r) rs) pack
    · exact Eq.mpr (congrArg (fun w => Tg_saved_code_d (u 2) (u 3) (u 4) (u 8) (u 9) w) ws) code
    · exact Eq.mpr (congrArg (fun w => ∀ a : Fin 5,
        Rd_entry_d (w ([22,19,40,41,42].get a)) ((v a).eval ρ) j) ws) images

set_predicate Tg_raw_archive_row_image_d / tg_raw_archive_row_image_m (D P i r) in M :=
  ⟪∃ m, ∃ v : 5, tg_raw_archive_image_sat_l(D, P, m, i, v) ∧ rt_tuple_sat_l(v, r)⟫

@[simp] theoremₛ tg_raw_archive_row_image_closed_l .. (D P i r : Term d)
    (hD hP hi) (hr : r.freeSupport = []) :
    (tg_raw_archive_row_image_m D P i r).FreeClosed := by
  simp -implicitDefEqProofs [hD, hP, hi, hr]

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 同一指定分支中的唯一档案像及实际增长

原档案的严格节点次序消去不同档案索引；五坐标像随后由同一锥腿唯一确定。
原继续边的增长直接使用实际模型列和锥交换方块，不另要求调用者提供中间像。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
variable {ω c o X₀ R₀ γ₀ D₀ C₀ S₀ A₀ A X K r a f H : M.Domain}

/-- 同一树节点的两个原档案像必相同，即使其展示索引尚未识别。 -/
theoremₛ Tg_raw_iteration_run_d.archive_image_unique_l
    (h : Tg_raw_iteration_run_d hZF ω c o X₀ R₀ γ₀ D₀ C₀ S₀ A₀ A X K r a f H)
    {U} (u : Tg_raw_iteration_union_d hZF ω c o X₀ R₀ γ₀ D₀ C₀ H U)
    {b d N W P m n i} {v w}
    (branch : It_branch_d ω (U 0) b) (cone : It_embedding_d (kp_pair_l (ZF.modelsKP hZF)) ω b (U 1) (U 2) d N W P)
    (hv : Tg_raw_archive_image_d (U 5) P m i v) (hw : Tg_raw_archive_image_d (U 5) P n i w) : v = w := by
  have hv₀ := hv
  have hw₀ := hw
  obtain_dep ⟨p,left,hp,cp,left_i,_⟩ := hv
  obtain_dep ⟨q,right,hq,cq,right_i,_⟩ := hw
  obtain_dep ⟨eq,_⟩ := h.archive_unique_l hZF u left right hp hq cp cq (left_i.trans right_i.symm)
  subst n
  have legs (i j) (hj : Rd_entry_d i j P) :
      ∀ x y z, Rd_entry_d x y j → Rd_entry_d x z j → y = z := by
    have hi := branch.subset i ((cone.domain i).mpr ⟨j,hj⟩)
    obtain_dep ⟨c,X,R,node,model⟩ := u.tree.diagram.model_l hZF hi
    exact (cone.elementary i j c X R hj node model).1.1.1.2
  exact (Tg_raw_archive_image_d.unique_l I hZF.1 u.archive.2.1.2 cone.function.2 legs hv₀ hw₀).2

/-- 实际两端档案及同一原继续边自动给出目标中的完整增长方程。 -/
theoremₛ Tg_raw_iteration_run_d.archive_growth_l
    (h)
    .. (u)
    {b d N W P m n p q j} {v w}
    (cone)
    (target : Smem_d I d N W) (nt : M.TransitiveSet N)
    (old row : Tg_raw_archive_row_d M.Domain)
    (old_entry : Rd_entry_d m p (U 5)) (new_entry : Rd_entry_d n q (U 5))
    (old_tuple : Rt_tuple_d old.values_d p) (new_tuple : Rt_tuple_d row.values_d q)
    (edge : It_map_d (U 2) old.i row.i j) (step : Tg_raw_archive_step_d I old row j)
    (hv : Tg_raw_archive_image_d (U 5) P m old.i v) (hw : Tg_raw_archive_image_d (U 5) P n row.i w) :
    v 1 = w 1 ∧ M.SuccessorOf (w 0) (v 0) ∧
    (∀ i : Fin 3, M.MemberSubset (v ([2,3,4].get i)) (w ([2,3,4].get i))) ∧
    ∃ x, Rd_entry_d (v 0) x (w 4) ∧ ∀ s, M.mem s (w 4) ↔ M.mem s (v 4) ∨ KPair_d M s (v 0) x := by
  obtain_dep ⟨old_node,old_model,_⟩ := h.archive_read_l hZF u old old_entry old_tuple
  obtain_dep ⟨new_node,new_model,_⟩ := h.archive_read_l hZF u row new_entry new_tuple
  have step₀ := step
  obtain_dep ⟨a,b,ca,cb,_⟩ := step
  obtain_dep ⟨_,l,hl,iv⟩ := hv.read_l I hZF.1 u.archive.2.1.2 old_entry old_tuple ca
  obtain_dep ⟨_,k,hk,iw⟩ := hw.read_l I hZF.1 u.archive.2.1.2 new_entry new_tuple cb
  have between := u.tree.diagram.elementary old.i row.i j old.c old.X old.R row.c row.X row.R
    edge old_node new_node old_model new_model
  have left := cone.elementary old.i l old.c old.X old.R hl old_node old_model
  have right := cone.elementary row.i k row.c row.X row.R hk new_node new_model
  balance [step₀.image_l, cone.commute, old.i, row.i, u.tree.omega, between.1.1, left.1.1.1]

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 原关系运行的偶数枝及同一锥中的控制像

当前节点的前驱并给出实际共尾枝。记录坐标沿原模型的真实锥腿读取，
十九项控制沿相邻边保持，因此在任一共同锥中有相同的像。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
variable {ω c o X₀ R₀ γ₀ D₀ C₀ S₀ A₀ A X K r a f H : M.Domain}

theoremₛ Tg_raw_iteration_run_d.even_branch_l
    (h : Tg_raw_iteration_run_d hZF ω c o X₀ R₀ γ₀ D₀ C₀ S₀ A₀ A X K r a f H)
    {U} (u : Tg_raw_iteration_union_d hZF ω c o X₀ R₀ γ₀ D₀ C₀ H U) :
    ∃ B, It_branch_d ω (U 0) B ∧ ∀ x, M.mem x B ↔ Tg_even_d (7 : Fin 66) H (U 0) x :=
  (h.frames_l hZF).even_branch_l hZF u.tree u.columns
    (fun _ _ v hs code => (h.read_l hZF v hs code).successor)

theoremₛ Tg_raw_iteration_run_d.node_l
    (h)
    .. (u)
    {i s} (v : Fin 66 → M.Domain) (hs : Rd_entry_d i s H) (code : Rt_tuple_d v s) :
    Rd_entry_d (v 7) (v 15) (U 1) := by
  obtain_dep ⟨p,pair,hp⟩ := (h.read_l hZF v hs code).node
  exact ⟨p,pair,(u.columns 1 p).mpr ⟨v,i,s,hs,code,hp⟩⟩

/-- 直接从每轮请求和同一条延伸边提取偶数枝所需的坐标。 -/
private theorem Tg_raw_iteration_run_d.even_trace_l
    (h : Tg_raw_iteration_run_d hZF ω c o X₀ R₀ γ₀ D₀ C₀ S₀ A₀ A X K r a f H)
    {U} (u : Tg_raw_iteration_union_d hZF ω c o X₀ R₀ γ₀ D₀ C₀ H U) :
    Tg_even_trace_d I 20 ω X H (U 1) (U 2) := by
  refine ⟨h.recursion.1, ?_, ?_⟩
  · intro i s hs
    obtain_dep ⟨v, ps, row⟩ := (h.rows i s hs).1
    have q := row.request
    exact ⟨v, ps, row.finite, h.node_l hZF u v hs ps,
      fun p hp => (u.columns 2 p).mpr ⟨v, i, s, hs, ps, hp⟩,
      row.model, ⟨_, _, q.context, q.numbers⟩, q.record, q.values⟩
  · intro i j s t succ hs ht
    obtain_dep ⟨_, _, v, w, ps, pt, _, _, _, _, _, k, _, _, _, edge, control, strict, _⟩ :=
      h.steps i j s t succ hs ht
    obtain_dep ⟨z, hz, ne, sub⟩ := strict
    exact ⟨v, w, ps, pt, k, z, edge, control, hz, ne, fun x _ => sub x⟩

theoremₛ Tg_raw_iteration_run_d.limit_values_l
    (h)
    .. (u)
    {B d N W P} (branch : ∀ x, M.mem x B ↔ Tg_even_d (7 : Fin 66) H (U 0) x)
    (cone : It_embedding_d (kp_pair_l (ZF.modelsKP hZF)) ω B (U 1) (U 2) d N W P) (b : Fin 46) :
    ∃ F, Fn0_d ω N F ∧ ∀ i x, Rd_entry_d i x F ↔ Tg_limit_value_d (7 : Fin 66) (Fin.natAdd 20 b) H P i x :=
  (h.even_trace_l hZF u).limit_values_l hZF u.tree branch cone b

theoremₛ Tg_raw_iteration_run_d.control_const_l
    (h)
    .. (u)
    {B d N W P} (branch cone) (b : Fin 19) :
    ∃ z, M.mem z N ∧ ∀ i x, Tg_limit_value_d (7 : Fin 66) (Fin.natAdd 20 (b.castAdd 27)) H P i x → x = z :=
  (h.even_trace_l hZF u).control_const_l hZF u.tree branch cone b

/-- 真实控制树上的历史严格延长，排除本枝的良基坍塌。 -/
theoremₛ Tg_raw_iteration_run_d.even_illfounded_l
    (h : Tg_raw_iteration_run_d hZF ω c o X₀ R₀ γ₀ D₀ C₀ S₀ A₀ A X K r a f H)
    {U} (u : Tg_raw_iteration_union_d hZF ω c o X₀ R₀ γ₀ D₀ C₀ H U) {B}
    (branch : ∀ x, M.mem x B ↔ Tg_even_d (7 : Fin 66) H (U 0) x) :
    ¬ It_wf_branch_d hZF ω ω (U 0) (U 1) (U 2) B :=
  (h.even_trace_l hZF u).illfounded_l hZF u.tree branch

/-- 原偶数枝及其实际直接极限同时构造；该极限的商关系不良基。 -/
theoremₛ Tg_raw_iteration_run_d.even_limit_l
    (h)
    .. (u) : ∃ B,
    It_ill_branch_d hZF ω ω (U 0) (U 1) (U 2) B ∧
      ∀ x, M.mem x B ↔ Tg_even_d (7 : Fin 66) H (U 0) x := by
  obtain_dep ⟨B, branch, values⟩ := h.even_branch_l hZF u
  exact ⟨B, (h.even_trace_l hZF u).limit_l hZF u.tree values branch, values⟩

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 原关系运行中的实际奇数尾段

非偶数节点的首次出现只能是同一次两步延伸新增的档案行。其父边和完整存档方程
一起进入原并树；与偶数枝分离后，尾段中的每条父边都来自真实继续步骤。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

noncomputable def Tg_raw_iteration_odd_d (H D T G B y : M.Domain) : Prop :=
  ∃ n s, ∃ v : Fin 66 → M.Domain, Rd_entry_d n s H ∧ Rt_tuple_d v s ∧ y = v 6 ∧
    ∃ k, ∃ row : Tg_raw_archive_row_d M.Domain, ∃ r, row.i = y ∧ Rd_entry_d (v 18) r D ∧
      Rt_tuple_d row.values_d r ∧
      Tg_raw_iteration_parent_d hZF (fun i => v (i.castAdd 46)) (fun i => v (Fin.natAdd 20 i)) k G row ∧
      It_pred_d T k y ∧ M.mem (v 7) B

/-- 尾段保留完整两端原档案、严格较早的索引及同一继续边上的三图方程。 -/
noncomputable def Tg_raw_archive_tail_d (J : kpair_convention_l.Interpretation M) (D T G B b : M.Domain) : Prop := ∃ z,
  M.mem z b ∧ ¬ M.mem z B ∧ Tg_odd_node_d D z ∧ ∀ y, M.mem y b → M.mem z y →
    ∃ m r, ∃ row : Tg_raw_archive_row_d M.Domain, Rd_entry_d m r D ∧ Rt_tuple_d row.values_d r ∧ row.i = y ∧
      ∃ l t, ∃ old : Tg_raw_archive_row_d M.Domain, ∃ j, M.mem l m ∧ Rd_entry_d l t D ∧ Rt_tuple_d old.values_d t ∧
        It_pred_d T old.i y ∧ M.mem old.i b ∧ ¬ M.mem old.i B ∧ (z = old.i ∨ M.mem z old.i) ∧
        It_map_d G old.i y j ∧ Tg_raw_archive_step_d J old row j

variable {ω c o X₀ R₀ γ₀ D₀ C₀ S₀ A₀ A X K r a f H : M.Domain}

theoremₛ Tg_raw_iteration_run_d.late_odd_l
    (h : Tg_raw_iteration_run_d hZF ω c o X₀ R₀ γ₀ D₀ C₀ S₀ A₀ A X K r a f H)
    {U : Fin 6 → M.Domain} (u : Tg_raw_iteration_union_d hZF ω c o X₀ R₀ γ₀ D₀ C₀ H U)
    {B e s₀ y : M.Domain} {v₀ : Fin 66 → M.Domain}
    (even : ∀ x, M.mem x B ↔ Tg_even_d (7 : Fin 66) H (U 0) x) (empty : ∀ x, ¬ M.mem x e)
    (first : Rd_entry_d e s₀ H) (code₀ : Rt_tuple_d v₀ s₀) (hy : M.mem y ω)
    (outside : ¬ M.mem y (v₀ 6)) (not_even : ¬ M.mem y B) :
    Tg_odd_node_d (U 5) y ∧ Tg_raw_iteration_odd_d hZF H (U 5) (U 0) (U 2) B y := by
  obtain_dep ⟨l,k,t,s,w,v,succ,ht,ct,hs,code,old,hyv⟩ :=
    (h.frames_l hZF).first_l hZF v₀ empty first code₀ hy outside
  obtain_dep ⟨_, _, step⟩ := h.steps l k t s succ ht hs
  have next := step.read_l hZF ct code
  obtain_dep ⟨a,T,Q,G,E,j,_,e₁,e₂,_,_,_,_,_,_,_,_,row,r,index,rc,parent,entries⟩ := next
  have index : row.i = w 6 := index
  have state := h.read_l hZF w ht ct
  have inside (b : Fin 6) {i j} (entry : Rd_entry_d i j (v ⟨8+b.val,by omega⟩)) : Rd_entry_d i j (U b) := by
    obtain_dep ⟨p,pair,hp⟩ := entry
    exact ⟨p,pair,(u.columns b p).mpr ⟨v,k,s,hs,code,hp⟩⟩
  have ha : M.mem a (w 6) := by
    obtain_dep ⟨_,_,choice⟩ := parent
    rcases choice with ⟨_,eq,_⟩ | ⟨_,l,r,old,_,_,entry,pack,eq,_⟩
    · exact eq.symm ▸ state.successor.predecessor_mem
    · have links := state.request.links l r old entry pack
      exact eq ▸ (state.tree.diagram.model_domain old.i).mpr ⟨old.c,links.2.1⟩
  have ve : M.mem (v 7) B :=
    (even _).mpr ⟨v, k, s, hs, code, u.tree.diagram.order.refl _ (h.read_l hZF v hs code).finite⟩
  obtain_dep ⟨eq, pred, lift⟩ := e₁.odd_stage_l hZF.1 (S := U 0) (L := U 2) e₂
    state.tree.diagram.order ha old hyv (fun e => not_even (e.symm ▸ ve))
    (fun i => u.restriction l t w ht ct i _ ha) (fun i => u.restriction k s v hs code i _)
    (fun h => inside 2 h)
  subst y
  have parent : Tg_raw_iteration_parent_d hZF (fun i => w (i.castAdd 46))
      (fun i => w (Fin.natAdd 20 i)) a (U 2) row := by
    obtain_dep ⟨j,edge,choice⟩ := parent
    exact ⟨j,lift edge,choice⟩
  have entry := inside 5 ((entries (w 18) r).mpr (Or.inr ⟨rfl,rfl⟩))
  have node : Tg_odd_node_d (U 5) (w 6) := by
    obtain_dep ⟨tail,pair,_⟩ := rc
    have pair : KPair_d M r row.i tail := pair
    exact ⟨w 18,r,tail,entry,index ▸ pair⟩
  exact_pack ⟨node,l,t,w,ht,ct,rfl,a,row,r,index,entry,rc,parent,pred,
    (even _).mpr ⟨w,l,t,ht,ct,u.tree.diagram.order.refl _ state.finite⟩⟩

/-- 与偶数枝分离后，实际树前驱仍在同一尾段；重置被排除，留下完整继续边。 -/
theoremₛ Tg_raw_iteration_run_d.odd_tail_l
    (h)
    .. (u) {B b}
    (even_branch : It_branch_d ω (U 0) B)
    (even)
    (branch : It_branch_d ω (U 0) b) (ne : b ≠ B) :
    Tg_odd_cofinal_d ω b (U 5) ∧ Tg_raw_archive_tail_d I (U 5) (U 0) (U 2) B b := by
  obtain_dep ⟨e, empty, he⟩ := u.tree.omega.1.1
  obtain_dep ⟨s₀, _, first⟩ := h.recursion.1.2.1 e he
  obtain_dep ⟨v₀, code₀, _⟩ := (h.rows e s₀ first).1
  have finite := ((h.frames_l hZF).read_l hZF v₀ first code₀).finite
  obtain_dep ⟨cofinal, z, hz, zn, node, later⟩ := branch.odd_segment_l hZF.1 u.tree.diagram.order
    even_branch ne finite (fun _ => h.late_odd_l hZF u even empty first code₀) (fun _ h => h.1)
  refine ⟨cofinal, z, hz, zn, node, ?_⟩
  intro y hy zy
  obtain_dep ⟨⟨_, n, s, v, hs, code, yv, k, row, r, index, entry, rc, parent, pred, ev⟩, prior⟩ :=
    later y hy zy
  obtain_dep ⟨kb, kn, ze⟩ := prior k pred
  obtain_dep ⟨j, edge, choice⟩ := parent
  have edge : It_map_d (U 2) k y j := by
    have edge : It_map_d (U 2) k (v 6) j := edge
    exact yv.symm ▸ edge
  rcases choice with ⟨_,eq,_⟩ | ⟨_,l,t,old,lt,_,old_entry,pack,eq,step⟩
  · have eq : k = v 7 := eq
    exact (kn (eq.symm ▸ ev)).elim
  · have old_entry : Rd_entry_d l t (U 5) := by
      obtain_dep ⟨p,pair,hp⟩ := old_entry
      exact ⟨p,pair,(u.columns 5 p).mpr ⟨v,n,s,hs,code,hp⟩⟩
    exact_pack ⟨v 18,r,row,entry,rc,index,l,t,old,j,lt,old_entry,pack,
      eq.symm ▸ pred,eq.symm ▸ kb,eq.symm ▸ kn,eq.symm ▸ ze,eq.symm ▸ edge,step⟩

/-- 枝上的完整档案尾段自动共尾；有限初段由尾段起点本身覆盖。 -/
theoremₛ Tg_raw_archive_tail_d.cofinal_l (hE : Extensional M)
    {J} {ω D T G B b}
    (tail : Tg_raw_archive_tail_d J D T G B b) (ordinal : M.IsOrdinal ω)
    (branch : It_branch_d ω T b) : Tg_odd_cofinal_d ω b D := by
  obtain_dep ⟨z, hz, _, node, later⟩ := tail
  apply branch.cofinal_of_tail_l hE ordinal hz node
  intro y hy zy
  obtain_dep ⟨m, r, row, entry, pack, index, _⟩ := later y hy zy
  obtain_dep ⟨t, pair, _⟩ := pack
  have pair : KPair_d M r row.i t := pair
  exact ⟨m, r, t, entry, index ▸ pair⟩

/-- 任意指定良基枝自动避开偶数枝，故拥有真实十一项档案及原三图的完整继续尾段。 -/
theoremₛ Tg_raw_iteration_run_d.wf_tail_l
    (h)
    .. (u)
    {b} (wf : It_wf_branch_d hZF ω ω (U 0) (U 1) (U 2) b) :
    ∃ B, It_ill_branch_d hZF ω ω (U 0) (U 1) (U 2) B ∧
      Tg_odd_cofinal_d ω b (U 5) ∧ Tg_raw_archive_tail_d I (U 5) (U 0) (U 2) B b := by
  obtain_dep ⟨B,ill,even⟩ := h.even_limit_l hZF u
  have ne : b ≠ B := fun eq => h.even_illfounded_l hZF u even (eq ▸ wf)
  exact ⟨B,ill,h.odd_tail_l hZF u ill.1 even wf.1 ne⟩

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 指定原奇数尾段的唯一目标节点列

实际相邻树节点列确定档案，档案与同一锥确定全部五个像。背景替换一次收集整列，
其每个相邻步骤保留同一树、长度后继、三图包含及恢复图精确追加。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

structure Tg_raw_archive_sequence_d (I : kpair_convention_l.Interpretation M)
    (ω N D P b L J F : M.Domain) : Prop extends Tg_node_sequence_d I ω N L F where
  indices : Fn0_d ω b J
  images : ∀ i r (v : Fin 5 → M.Domain), Rd_entry_d i r F → Rt_tuple_d v r →
    ∃ k m, Rd_entry_d i k J ∧ Tg_raw_archive_image_d D P m k v
  equations : ∀ i j r s (v w : Fin 5 → M.Domain), M.SuccessorOf j i →
    Rd_entry_d i r F → Rd_entry_d j s F → Rt_tuple_d v r → Rt_tuple_d w s →
      v 1 = w 1 ∧ ∃ x, Rd_entry_d (v 0) x (w 4) ∧
        ∀ p, M.mem p (w 4) ↔ M.mem p (v 4) ∨ KPair_d M p (v 0) x

variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
variable {ω c o X₀ R₀ γ₀ D₀ C₀ S₀ A₀ A X K r a f H : M.Domain}

theoremₛ Tg_raw_iteration_run_d.archive_sequence_l
    (h : Tg_raw_iteration_run_d hZF ω c o X₀ R₀ γ₀ D₀ C₀ S₀ A₀ A X K r a f H)
    {U} (u : Tg_raw_iteration_union_d hZF ω c o X₀ R₀ γ₀ D₀ C₀ H U)
    {B b d N W P} (branch : It_branch_d ω (U 0) b)
    (tail : Tg_raw_archive_tail_d I (U 5) (U 0) (U 2) B b)
    (cone : It_embedding_d (kp_pair_l (ZF.modelsKP hZF)) ω b (U 1) (U 2) d N W P)
    (target : Smem_d I d N W) (nt : M.TransitiveSet N) :
    ∃ L J F, Tg_raw_archive_sequence_d I ω N (U 5) P b L J F := by
  obtain_dep ⟨z, hz, _, _, late⟩ := tail
  have chain := branch.archive_chain_l hZF u.tree.omega u.tree.diagram.order hz nt
    (Tg_raw_archive_image_d (U 5) P) (fun hv hw => h.archive_image_unique_l hZF u branch cone hv hw)
  -- 尾段给出的旧行确实在当前节点的直接前驱上。
  obtain_dep ⟨L, J, F, nodes, jf, images, equations⟩ := chain (by
    intro x y hy zy pred
    obtain_dep ⟨n, q, row, entry, tuple, idx, m, p, old, j, _, prior, pack, pk, kb, _, _, edge, step⟩ :=
      late y hy zy
    have eq := pk.unique_l hZF u.tree.diagram.order pred (branch.subset y hy)
    obtain_dep ⟨v, finite, members, node, left⟩ := h.archive_images_l hZF u cone target nt old prior pack kb
    obtain_dep ⟨w, _, _, _, right⟩ := h.archive_images_l hZF u cone target nt row entry tuple (idx.symm ▸ hy)
    have grow := h.archive_growth_l hZF u cone target nt old row prior entry pack tuple
      (idx.symm ▸ edge) step left right
    exact ⟨m, n, v, w, eq ▸ left, idx ▸ right, finite, members, node, grow⟩) (by
    intro J total unique
    obtainₛ L, ls, F, ff, fs := ⟪i ∈ ω ↦ r |
      ∃ k, Rd_entry_d(i, k, J) ∧ Tg_raw_archive_row_image_d(⌜U 5⌝ₛ, P, k, r)⟫ using I
    case total => exact total
    case unique => exact unique
    exact ⟨L, F, fn0_of_function_l (ZF.modelsKP hZF) ff, fun i r hr => ((fs i r).mp hr).2⟩)
  exact ⟨L, J, F, nodes, jf, images, equations⟩

end YesMetaZFC.SetTheory.LargeCardinal
