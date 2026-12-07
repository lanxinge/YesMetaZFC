import YesMetaZFC.SetTheory.Pmax.Condition.HistoryHereditary

/-! # 受保护片段中真实 NS 及末模型上的迹 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 传递片段包含 Ω 的全部子集时，零集见证的 club 也在片段中。 -/
theorem co_native_ns_l {K Ω NS : M.Domain} (trans : M.TransitiveSet K) (ΩK : M.mem Ω K) (nK : M.mem NS K)
    (cover : ∀ C, M.MemberSubset C Ω → M.mem C K) (ns : Ns_ideal_d Ω NS) :
    let hn : Nonempty {x : M.Domain // M.mem x K} := ⟨⟨Ω,ΩK⟩⟩
    Ns_ideal_d (M := rt_model_l K hn) ⟨Ω,ΩK⟩ ⟨NS,nK⟩ := by
  let hn : Nonempty {x : M.Domain // M.mem x K} := ⟨⟨Ω,ΩK⟩⟩
  let N := rt_model_l K hn
  let e : N.Domain → M.Domain := Subtype.val
  let o : N.Domain := ⟨Ω,ΩK⟩
  have full a y : M.mem y (e a) ↔ ∃ x : N.Domain, N.mem x a ∧ e x = y := by
    exact ⟨fun hy => ⟨⟨y,trans a.val a.property y hy⟩,hy,rfl⟩,fun ⟨x,hx,h⟩ => h ▸ hx⟩
  have club C : Oc_club_d Ω (e C) ↔ Oc_club_d (M := N) o C :=
    oc_club_transfer_l e (fun _ _ h => Subtype.ext h) full o C
  change Ns_ideal_d (M := N) o ⟨NS,nK⟩
  intro A
  constructor
  · intro AJ
    obtain_dep ⟨sub,C,cl,dis⟩ := (ns A.val).mp AJ
    let B : N.Domain := ⟨C,cover C cl.1.1⟩
    exact ⟨fun x hx => sub x.val hx,B,(club B).mp cl,fun a ha ac => dis a.val ha ac⟩
  · rintro ⟨sub,C,hC,dis⟩
    refine (ns A.val).mpr ⟨?_,C.val,(club C).mpr hC,?_⟩
    · intro a aA
      exact sub ⟨a,trans A.val A.property a aA⟩ aA
    · intro a aA aC
      exact dis ⟨a,trans A.val A.property a aA⟩ aA aC

/-- 在真正 Hχ 内部识别同一个背景 NS，并逐项读出同一个末端理想迹。 -/
theorem co_hchi_ns_l {χ K Ω NS P Y J : M.Domain} (lim : M.IsLimitOrdinal χ) (layer : H_d I χ K)
    (Ωχ : M.mem Ω χ) (power : M.IsPowerSetOf P Ω) (pK : M.mem P K) (ns : Ns_ideal_d Ω NS)
    (yK : M.mem Y K) (jK : M.mem J K) (trace : ∀ A, M.mem A J ↔ M.mem A Y ∧ M.mem A NS) :
    ∃ ΩK : M.mem Ω K, ∃ nK : M.mem NS K,
      let hn : Nonempty {x : M.Domain // M.mem x K} := ⟨⟨Ω,ΩK⟩⟩
      let N := rt_model_l K hn
      Ns_ideal_d (M := N) ⟨Ω,ΩK⟩ ⟨NS,nK⟩ ∧
      ∀ A : N.Domain, N.mem A ⟨J,jK⟩ ↔ N.mem A ⟨Y,yK⟩ ∧ N.mem A ⟨NS,nK⟩ := by
  have ΩK := ZF.h_ordinal_l I Z lim layer Ωχ
  have nK := ZF.h_subsets_l I Z lim layer pK NS (fun A AJ => (power A).mpr ((ns A).mp AJ).1)
  exact ⟨ΩK,nK,co_native_ns_l (ZF.h_transitive_l I Z layer) ΩK nK
    (ZF.h_subsets_l I Z lim layer ΩK) ns,fun A => trace A.val⟩

end YesMetaZFC.SetTheory.Pmax
