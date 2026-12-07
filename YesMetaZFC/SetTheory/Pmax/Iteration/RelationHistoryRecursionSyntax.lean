import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryState
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistorySuccessor
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryAlignment

section _merged_0_RelationHistoryLiftSuccessor
/-! # 由原滤子和根参数驱动实际历史的后继追加 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 从递归图本身取末行，并沿根图运输所有闭性与理想。随后读取给定小滤子和原箭头，
    构造大后继并写回实际递归图。新大箭头携带同一规格的泛型超幂证书。 -/
theorem il_history_lift_successor_l
    {ω γ α ξ T₀ Q₀ G₀ V₀ H z s c₀ X₀ R₀ n₀ N₀ W₀ m₀ f₀ κ₀ ζ₀ P₀ J₀ J₀' : M.Domain} {u : Fin 8 → M.Domain}
    (hw : M.IsOmega ω) (hs : M.SuccessorOf α ξ) (ha : M.mem α γ)
    (fixed : It_diagram_d I ω γ T₀ Q₀ G₀)
    (linear : ∀ i j, M.mem j γ → M.mem i j → Rd_entry_d i j T₀)
    (steps : Il_input_successors_d Z ω γ Q₀ G₀ z κ₀ J₀ V₀)
    (pre : Il_input_prefix_d Z ω T₀ Q₀ G₀ α H)
    (root : Rd_entry_d z s H) (code : Rt_tuple_d u s)
    (zc : Rd_entry_d z c₀ (u 2)) (zn : Rd_entry_d z n₀ (u 4))
    (zm : Rd_entry_d z m₀ (u 6)) (zf : Rd_entry_d z f₀ (u 7))
    (mx₀ : Smdl_d I c₀ X₀ R₀) (mn₀ : Smdl_d I n₀ N₀ W₀)
    (k₀ : Rd_entry_d κ₀ ζ₀ f₀) (j₀ : Rd_entry_d J₀ J₀' f₀)
    (mk : M.mem ζ₀ N₀) (mm : M.mem m₀ N₀) (mp : M.mem P₀ N₀) (mj : M.mem J₀' N₀)
    (kpX : (smdl_structure_l I (R := R₀) mx₀.2.1).Models KP)
    (kpN : (smdl_structure_l I (R := W₀) mn₀.2.1).Models KP)
    (thX : Sc_theory_d I ω X₀ R₀) (thN : Sc_theory_d I ω N₀ W₀)
    (uX : Sc_uniform_d I ω X₀ R₀ κ₀) (uN : Sc_uniform_d I ω N₀ W₀ ζ₀)
    (bd : Il_budget_d (M := smdl_structure_l I (R := W₀) mn₀.2.1) ⟨ζ₀,mk⟩ ⟨m₀,mm⟩ ⟨P₀,mp⟩)
    (id : Id_ideal_d (M := smdl_structure_l I (R := W₀) mn₀.2.1) ⟨ζ₀,mk⟩ ⟨J₀',mj⟩) :
    ∃ H' r, ∃ w : Fin 8 → M.Domain, Rt_tuple_d w r ∧ M.SuccessorOf (w 0) α ∧
      Il_input_prefix_d Z ω T₀ Q₀ G₀ (w 0) H' ∧
      (∀ i t, Rd_entry_d i t H' ↔ Rd_entry_d i t H ∨ i = α ∧ t = r) ∧
      ∃ H₀ a j n N W q ζ J' f L b C S l, Rd_entry_d α H₀ V₀ ∧ Rd_entry_d α a Q₀ ∧
        It_map_d (w 3) ξ α j ∧ Rd_entry_d ξ n (w 4) ∧ Smdl_d I n N W ∧
        It_map_d (w 5) z ξ q ∧ Rd_entry_d ζ₀ ζ q ∧ Rd_entry_d J₀' J' q ∧
        Rd_entry_d ξ f (w 7) ∧ (∀ y, M.mem y L ↔ ∃ x, M.mem x H₀ ∧ Rd_entry_d x y f) ∧
        Rd_entry_d α b (w 4) ∧ It_map_d (w 5) ξ α l ∧ Il_succ_d I ω n N W ζ J' L b C S l := by
  obtain_dep ⟨T,Q,G,small,seq,inputT,inputQ,inputG⟩ := pre
  obtain_dep ⟨r,v,last,cv,e₀,e₁,e₂,e₃,frame,contains⟩ := seq.last_l Z small hs
  let Q' := v 4
  let G' := v 5
  let A := v 6
  let F := v 7
  let t : Fin 8 → M.Domain := fun i => [α,T,Q,G,Q',G',A,F].get i
  have vt : v = t := funext (Fin.cases e₀ (Fin.cases e₁ (Fin.cases e₂ (Fin.cases e₃
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))))))))
  have fr : Il_frame_d I ω α T t := vt ▸ frame
  have ct : Rt_tuple_d t r := vt ▸ cv
  have inc (i : Fin 6) := contains z s u root code i
  have push {a b C D : M.Domain} (h : M.MemberSubset C D) (ab : Rd_entry_d a b C) : Rd_entry_d a b D := by
    obtain_dep ⟨p,pa,hp⟩ := ab
    exact ⟨p,pa,h p hp⟩
  have zc' : Rd_entry_d z c₀ Q := e₂ ▸ push (inc 0) zc
  have zn' : Rd_entry_d z n₀ Q' := push (inc 2) zn
  have zm' : Rd_entry_d z m₀ A := push (inc 4) zm
  have zf' : Rd_entry_d z f₀ F := push (inc 5) zf
  have ξγ := fixed.order.ordinal.transitive α ha ξ hs.predecessor_mem
  have into i (hi : M.mem i α) : Rd_entry_d i ξ T₀ := by
    rcases (hs i).mp hi with lt | eq
    · exact linear i ξ ξγ lt
    · exact (Z.1.eq_of_same_members i ξ eq).symm ▸ fixed.order.refl ξ ξγ
  obtain_dep ⟨c,X,R,ξc,mx⟩ := fixed.model_l Z ξγ
  obtain_dep ⟨a,B,V,αa,dst⟩ := fixed.model_l Z ha
  obtain ⟨j,ξj⟩ := fixed.map_l Z (linear ξ α ha hs.predecessor_mem)
  have ic := (inputQ ξ c).mpr ⟨hs.predecessor_mem,ξc⟩
  obtain ⟨p,zp₀⟩ := fixed.map_l Z (into z ((seq.domain z).mpr ⟨s,root⟩))
  have zp := (inputG z ξ p).mpr ⟨hs.predecessor_mem,zp₀⟩
  have ep := small.elementary z ξ p c₀ X₀ R₀ c X R zp zc' ic mx₀ mx
  have rootMap := (fr.pair.row z m₀ f₀ c₀ X₀ R₀ n₀ N₀ W₀ zm' zf' zc' zn' mx₀ mn₀).2.1
  obtain_dep ⟨κ,_,ki⟩ := ep.1.1.2.2 κ₀ (rootMap.1.input_mem_of_pairMember k₀)
  obtain_dep ⟨J,_,ji⟩ := ep.1.1.2.2 J₀ (rootMap.1.input_mem_of_pairMember j₀)
  obtain_dep ⟨H₀,hH,given⟩ := steps.2 α ξ ha hs
  have given := given p κ J c X R a B V j zp₀ ki ji ξc mx αa dst ξj
  obtain_dep ⟨n,N,W,in₀,mn⟩ := fr.large.model_l Z hs.predecessor_mem
  obtain_dep ⟨q,m,f,ζ,P,J',D,d,S,zq,im,if₀,mq,kq,jq',jq,kf,jf,cut,sub,fb,fe,
      kp₁,kp₂,th₁,th₂,u₁,u₂,kD,pD,jD,mN,budget,ideal⟩ :=
    il_history_state_l Z hw small fr.large fr.pair zc' zn' ic in₀ zm' zf' zp mx₀ mn₀ mx mn
      k₀ j₀ ki ji mk mm mp mj kpX kpN thX thN uX uN bd id
  obtain_dep ⟨L,b,C,S₁,l,m',D',d',S',f',ζ',P',J'',hf,archive,ml,cut',sub',bj,ef,square,_⟩ :=
    il_given_successor_l Z hw mx sub cut mN pD fe fb kf jf kp₁ kp₂ th₁ th₂ u₁ u₂ budget ideal given
  have su := (given.arrow_l Z).2
  obtain_dep ⟨big',sv⟩ := archive.arrow_l Z
  have inj : M.IsSetInjectionFromTo I f' B C := ⟨bj.1.1.mono_target_l I sub'.subset,bj.1.2⟩
  have onto y : Rd_entry_d y m' S₁ ↔ ∃ x, Rd_entry_d x y f' :=
    (cut' y).symm.trans ⟨fun yd => (bj.2 y yd).imp fun _ h => h.2,fun ⟨x,xy⟩ => bj.1.1.output_mem_of_pairMember xy⟩
  have atomic x y a b (xa : Rd_entry_d x a f') (yb : Rd_entry_d y b f') :
      Rd_entry_d x y V ↔ Rd_entry_d a b S₁ :=
    (ef.relation_l I Z hw dst sub'.target xa yb).trans
      ((sub'.relation a b).trans (and_iff_right (bj.1.1.output_mem_of_pairMember xa) |>.trans
        (and_iff_right (bj.1.1.output_mem_of_pairMember yb))))
  obtain_dep ⟨H',s,w,cs,hs',fr',seq',order,models,maps,ib,mi,fi,sj,bj',entries⟩ :=
    il_history_append_successor_l Z hw hs small seq last ct ic in₀ im if₀ mx mn dst big' su sv ml inj onto atomic square
  have αs := (entries α s).mpr (.inr ⟨rfl,rfl⟩)
  have old (i : Fin 6) := seq'.keep ξ α r s t w hs.predecessor_mem ((entries ξ r).mpr (.inl last)) αs ct cs i
  have q' : It_map_d (w 5) z ξ q := by
    obtain_dep ⟨p,hp,hq⟩ := zq
    exact ⟨p,hp,push (old 3) hq⟩
  have ext i j : Rd_entry_d i j (w 1) ↔ Rd_entry_d i j T ∨ j = α ∧ (i = α ∨ M.mem i α) := by
    refine (order i j).trans (or_congr Iff.rfl (and_congr_right fun _ => or_congr Iff.rfl ⟨?_,?_⟩))
    · intro h
      exact ((hs i).mpr ((small.order.forward i ξ h).elim
        (fun e => .inr (e ▸ fun _ => Iff.rfl)) Or.inl))
    · intro hi
      exact (inputT i ξ).mpr ⟨hs.predecessor_mem,into i hi⟩
  have oldG i k g (hk : M.mem k α) : It_map_d (w 3) i k g ↔ It_map_d G₀ i k g := by
    obtain_dep ⟨e,read⟩ := maps
    exact (read i k g).trans ⟨fun h => h.elim (fun a => ((inputG i k g).mp a).2)
      (fun a => (KP.mem_irrefl_d (ZF.modelsKP Z) α (a.1 ▸ hk)).elim),
      fun a => .inl ((inputG i k g).mpr ⟨hk,a⟩)⟩
  have legs i (hi : M.mem i α) : ∃ k g t, M.mem k α ∧
      It_map_d G₀ i k g ∧ It_map_d G₀ k α t ∧ It_map_d (w 3) k α t := by
    obtain_dep ⟨g,ig⟩ := fixed.map_l Z (into i hi)
    exact_pack ⟨ξ,g,j,hs.predecessor_mem,ig,ξj,sj⟩
  have pre' := il_input_append_align_l Z fixed fr'.small linear ha hs' αa seq' inputT inputQ ext models oldG legs
  exact_pack ⟨H',s,w,cs,hs',pre',entries,H₀,a,j,n,N,W,q,ζ,J',f,L,b,C,S₁,l,hH,αa,sj,
    push (old 2) in₀,mn,q',kq,jq,push (old 5) if₀,hf,ib,bj',archive⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_RelationHistoryLiftSuccessor

section _merged_1_RelationHistoryRecursionSyntax
/-! # 全长提升的一阶递归规则 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 当前记录包含其两张完整局部图。小图和序均按固定输入逐项读取。 -/
set_predicate Il_lift_row_d / il_lift_row_m (ω T Q G i r v:8) in M using Z, I, Z.1 :=
  ⟪rt_tuple_sat_l(v,r) ∧ Formula.satisfies_isSuccessor_iff(v[0] ,i) ∧
    il_paired_diagram_read_l(ω,v[0] ,v[1] ,v[2] ,v[3] ,v[4] ,v[5] ,v[6] ,v[7]) ∧
    (∀ k j, esp_entry(k,j,v[1]) ↔ j ∈ v[0] ∧ esp_entry(k,j,T)) ∧
    (∀ j a, esp_entry(j,a,v[2]) ↔ j ∈ v[0] ∧ esp_entry(j,a,Q)) ∧
    ∀ k j f, It_map_d(v[3] ,k,j,f) ↔ j ∈ v[0] ∧ It_map_d(G,k,j,f)⟫

/-- 后继项记录大滤子是原小滤子的实际像，并给大箭头同一泛型超幂证书。 -/
set_predicate Il_lift_succ_d / il_lift_succ_m (ω z κ J V i k v:8) in M using I, Z.1 :=
  ⟪∃ H n N W q ζ J' f L b C S l,
    esp_entry(i,H,V) ∧ esp_entry(k,n,v[4]) ∧ Smdl_d(n,N,W) ∧
    It_map_d(v[5] ,z,k,q) ∧ esp_entry(κ,ζ,q) ∧ esp_entry(J,J',q) ∧ esp_entry(k,f,v[7]) ∧
    (∀ y, y ∈ L ↔ ∃ x ∈ H, esp_entry(x,y,f)) ∧
    esp_entry(i,b,v[4]) ∧ It_map_d(v[5] ,k,i,l) ∧ Il_succ_d(ω,n,N,W,ζ,J',L,b,C,S,l)⟫

/-- 极限项保留新大行的全覆盖，覆盖沿实际写入的极限腿发生。 -/
set_predicate Il_lift_lim_d / il_lift_lim_m (i v:8) in M using I, Z.1 :=
  ⟪∃ d Y W, esp_entry(i,d,v[4]) ∧ Smdl_d(d,Y,W) ∧
    ∀ y ∈ Y, ∃ k ∈ i, ∃ g x, It_map_d(v[5] ,k,i,g) ∧ esp_entry(x,y,g)⟫

/-- 根项固定原大模型、内部小模型对象及起始成员截面的恒等比较。 -/
set_predicate Il_lift_root_d / il_lift_root_m (z c m D v:8) in M using Z.1 :=
  ⟪esp_entry(z,c,v[4]) ∧ esp_entry(z,m,v[6]) ∧
    ∃ f, esp_entry(z,f,v[7]) ∧ ∀ x y, esp_entry(x,y,f) ↔ x ∈ D ∧ esp_eq(x,y)⟫

/-- 原递归图的每个值是一个实际双行前缀，包括新边的数学证书及全部旧列的包含。 -/
set_predicate Il_lift_next_d / il_lift_next_m (ω γ T Q G V z κ J c m D H r) in M using Z, I, Z.1 :=
  ⟪∃ i, i ∈ γ ∧ Formula.satisfies_isOrdinal_iff(i) ∧ esp_function(H) ∧ esp_domain(i,H) ∧
    ∃ v : 8, Il_lift_row_d(ω,T,Q,G,i,r,v) ∧
      (∀ j s, esp_entry(j,s,H) → ∀ u : 8, rt_tuple_sat_l(u,s) →
        (⋀ᶠ a : 6, u[⌜Fin.natAdd 2 a⌝ₛ] ⊆ v[⌜Fin.natAdd 2 a⌝ₛ])) ∧
      (esp_eq(i,z) → Il_lift_root_d(z,c,m,D,v)) ∧
      (∀ k, Formula.satisfies_isSuccessor_iff(i,k) → Il_lift_succ_d(ω,z,κ,J,V,i,k,v)) ∧
      (KP.limit0_sat_l(i) → Il_lift_lim_d(i,v))⟫

/-- 完整提升的对象语言规格。坏迭代检查可以直接读取大行及全部实际过渡。 -/
set_predicate Il_lifted_d / il_lifted_m (ω z κ J V c m D v:8) in M using Z, I, Z.1 :=
  ⟪it_diagram_sat_l(ω,v[0] ,v[1] ,v[4] ,v[5]) ∧
    il_pair_rows_sat_l(v[0] ,v[2] ,v[3] ,v[4] ,v[5] ,v[6] ,v[7]) ∧
    Il_lift_root_d(z,c,m,D,v) ∧
    (∀ i k, i ∈ v[0] → Formula.satisfies_isSuccessor_iff(i,k) → Il_lift_succ_d(ω,z,κ,J,V,i,k,v)) ∧
    Il_input_limits_d(v[0] ,v[4] ,v[5])⟫

end YesMetaZFC.SetTheory.Pmax
end _merged_1_RelationHistoryRecursionSyntax
