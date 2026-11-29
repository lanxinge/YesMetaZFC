import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryState
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistorySuccessor
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryAlignment

/-! # 由原滤子和根参数驱动实际历史的后继追加 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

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
  obtain ⟨T,Q,G,small,seq,inputT,inputQ,inputG⟩ := pre
  obtain ⟨r,v,last,cv,e₀,e₁,e₂,e₃,frame,contains⟩ := seq.last_l Z small hs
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
    obtain ⟨p,pa,hp⟩ := ab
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
  obtain ⟨c,X,R,ξc,mx⟩ := fixed.model_l Z ξγ
  obtain ⟨a,B,V,αa,dst⟩ := fixed.model_l Z ha
  obtain ⟨j,ξj⟩ := fixed.map_l Z (linear ξ α ha hs.predecessor_mem)
  have ic := (inputQ ξ c).mpr ⟨hs.predecessor_mem,ξc⟩
  obtain ⟨p,zp₀⟩ := fixed.map_l Z (into z ((seq.domain z).mpr ⟨s,root⟩))
  have zp := (inputG z ξ p).mpr ⟨hs.predecessor_mem,zp₀⟩
  have ep := small.elementary z ξ p c₀ X₀ R₀ c X R zp zc' ic mx₀ mx
  have rootMap := (fr.pair.row z m₀ f₀ c₀ X₀ R₀ n₀ N₀ W₀ zm' zf' zc' zn' mx₀ mn₀).2.1
  obtain ⟨κ,_,ki⟩ := ep.1.1.2.2 κ₀ (rootMap.1.input_mem_of_pairMember k₀)
  obtain ⟨J,_,ji⟩ := ep.1.1.2.2 J₀ (rootMap.1.input_mem_of_pairMember j₀)
  obtain ⟨H₀,hH,given⟩ := steps.2 α ξ ha hs
  have given := given p κ J c X R a B V j zp₀ ki ji ξc mx αa dst ξj
  obtain ⟨n,N,W,in₀,mn⟩ := fr.large.model_l Z hs.predecessor_mem
  obtain ⟨q,m,f,ζ,P,J',D,d,S,zq,im,if₀,mq,kq,jq',jq,kf,jf,cut,sub,fb,fe,
      kp₁,kp₂,th₁,th₂,u₁,u₂,kD,pD,jD,mN,budget,ideal⟩ :=
    il_history_state_l Z hw small fr.large fr.pair zc' zn' ic in₀ zm' zf' zp mx₀ mn₀ mx mn
      k₀ j₀ ki ji mk mm mp mj kpX kpN thX thN uX uN bd id
  obtain ⟨L,b,C,S₁,l,m',D',d',S',f',ζ',P',J'',hf,archive,ml,cut',sub',bj,ef,square,_⟩ :=
    il_given_successor_l Z hw mx sub cut mN pD fe fb kf jf kp₁ kp₂ th₁ th₂ u₁ u₂ budget ideal given
  have su := (given.arrow_l Z).2
  obtain ⟨big',sv⟩ := archive.arrow_l Z
  have inj : M.IsSetInjectionFromTo I f' B C := ⟨bj.1.1.mono_target_l I sub'.subset,bj.1.2⟩
  have onto y : Rd_entry_d y m' S₁ ↔ ∃ x, Rd_entry_d x y f' :=
    (cut' y).symm.trans ⟨fun yd => (bj.2 y yd).imp fun _ h => h.2,fun ⟨x,xy⟩ => bj.1.1.output_mem_of_pairMember xy⟩
  have atomic x y a b (xa : Rd_entry_d x a f') (yb : Rd_entry_d y b f') :
      Rd_entry_d x y V ↔ Rd_entry_d a b S₁ :=
    (ef.relation_l I Z hw dst sub'.target xa yb).trans
      ((sub'.relation a b).trans (and_iff_right (bj.1.1.output_mem_of_pairMember xa) |>.trans
        (and_iff_right (bj.1.1.output_mem_of_pairMember yb))))
  obtain ⟨H',s,w,cs,hs',fr',seq',order,models,maps,ib,mi,fi,sj,bj',entries⟩ :=
    il_history_append_successor_l Z hw hs small seq last ct ic in₀ im if₀ mx mn dst big' su sv ml inj onto atomic square
  have αs := (entries α s).mpr (.inr ⟨rfl,rfl⟩)
  have old (i : Fin 6) := seq'.keep ξ α r s t w hs.predecessor_mem ((entries ξ r).mpr (.inl last)) αs ct cs i
  have q' : It_map_d (w 5) z ξ q := by
    obtain ⟨p,hp,hq⟩ := zq
    exact ⟨p,hp,push (old 3) hq⟩
  have ext i j : Rd_entry_d i j (w 1) ↔ Rd_entry_d i j T ∨ j = α ∧ (i = α ∨ M.mem i α) := by
    refine (order i j).trans (or_congr Iff.rfl (and_congr_right fun _ => or_congr Iff.rfl ⟨?_,?_⟩))
    · intro h
      exact ((hs i).mpr ((small.order.forward i ξ h).elim
        (fun e => .inr (e ▸ fun _ => Iff.rfl)) Or.inl))
    · intro hi
      exact (inputT i ξ).mpr ⟨hs.predecessor_mem,into i hi⟩
  have oldG i k g (hk : M.mem k α) : It_map_d (w 3) i k g ↔ It_map_d G₀ i k g := by
    obtain ⟨e,read⟩ := maps
    exact (read i k g).trans ⟨fun h => h.elim (fun a => ((inputG i k g).mp a).2)
      (fun a => (KP.mem_irrefl_d (ZF.modelsKP Z) α (a.1 ▸ hk)).elim),
      fun a => .inl ((inputG i k g).mpr ⟨hk,a⟩)⟩
  have legs i (hi : M.mem i α) : ∃ k g t, M.mem k α ∧
      It_map_d G₀ i k g ∧ It_map_d G₀ k α t ∧ It_map_d (w 3) k α t := by
    obtain ⟨g,ig⟩ := fixed.map_l Z (into i hi)
    exact ⟨ξ,g,j,hs.predecessor_mem,ig,ξj,sj⟩
  have pre' := il_input_append_align_l Z fixed fr'.small linear ha hs' αa seq' inputT inputQ ext models oldG legs
  exact ⟨H',s,w,cs,hs',pre',entries,H₀,a,j,n,N,W,q,ζ,J',f,L,b,C,S₁,l,hH,αa,sj,
    push (old 2) in₀,mn,q',kq,jq,push (old 5) if₀,hf,ib,bj',archive⟩

end YesMetaZFC.SetTheory.Pmax
