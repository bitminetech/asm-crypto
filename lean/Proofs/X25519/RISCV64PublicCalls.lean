import Proofs.X25519.RISCV64SwapReplay
import Proofs.Poly1305.RISCV64TraceFlow

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Poly1305.RISCV64 (PublicFlow publicPath public_path observations execute)
open Crypto.X25519.Ladder.ARM64 (workSite workAt)

private def rightAddress : Work → List Reg
  | .scale .. => []
  | _ => [12]

private def addresses (job : Work) : List Reg := [1, 2, 10, 11] ++ rightAddress job

private theorem field_public_check (job : Work) :
    (publicPath (fieldProgram job) (addresses job)).isSome = true := by
  cases job with
  | add a b c => exact (show (publicPath (fieldProgram (.add .temp .x2 .z2)) (addresses (.add .temp .x2 .z2))).isSome = true by decide +kernel)
  | sub a b c => exact (show (publicPath (fieldProgram (.sub .temp .x2 .z2)) (addresses (.sub .temp .x2 .z2))).isSome = true by decide +kernel)
  | mul a b c => exact (show (publicPath (fieldProgram (.mul .temp .x2 .z2)) (addresses (.mul .temp .x2 .z2))).isSome = true by decide +kernel)
  | scale a b => exact (show (publicPath (fieldProgram (.scale .temp .x2)) (addresses (.scale .temp .x2))).isSome = true by decide +kernel)

private theorem call_argument_agrees {base : Addr} {s t : CPU} {i : Fin 24}
    (a : CallEffect base i s) (b : CallEffect base i t) (sp : s.reg 2 = t.reg 2)
    (j : Nat) (slot : Slot) (hit : (argumentsAt i).localSlots[j]? = some slot) :
    (called i s).reg (BitVec.ofNat 5 (10 + j)) = (called i t).reg (BitVec.ofNat 5 (10 + j)) := by
  rw [a.arguments j slot hit, b.arguments j slot hit, sp]

theorem field_events_agree {base : Addr} {s t : CPU} {i : Fin 24} {job : Work}
    (a : s.pc = base + BitVec.ofNat 64 (prepareOffset i))
    (b : t.pc = base + BitVec.ofNat 64 (prepareOffset i)) (sp : s.reg 2 = t.reg 2)
    (plan : argumentsAt i = workArguments job) :
    fieldEvents i job s = fieldEvents i job t := by
  let l := call_effect base i s a
  let r := call_effect base i t b
  obtain ⟨_, qualifies⟩ := Option.isSome_iff_exists.mp (field_public_check job)
  suffices equal : PublicFlow (addresses job) (called i s) (called i t) by
    have body := (public_path qualifies equal).1
    unfold fieldEvents callEvents
    rw [call_trace_agrees i (a.trans b.symm), body]
  refine ⟨l.target.trans r.target.symm, ?_⟩
  intro reg held
  rw [addresses, List.mem_append] at held
  rcases held with basic | right
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at basic
    rcases basic with rfl | rfl | rfl | rfl
    · exact l.link.trans r.link.symm
    · exact l.stack.trans (sp.trans r.stack.symm)
    · cases job with
      | add dst src rhs => exact call_argument_agrees l r sp 0 src (by rw [plan]; rfl)
      | sub dst src rhs => exact call_argument_agrees l r sp 0 src (by rw [plan]; rfl)
      | mul dst src rhs => exact call_argument_agrees l r sp 0 src (by rw [plan]; rfl)
      | scale dst src => exact call_argument_agrees l r sp 0 src (by rw [plan]; rfl)
    · cases job with
      | add dst src rhs => exact call_argument_agrees l r sp 1 rhs (by rw [plan]; rfl)
      | sub dst src rhs => exact call_argument_agrees l r sp 1 rhs (by rw [plan]; rfl)
      | mul dst src rhs => exact call_argument_agrees l r sp 1 rhs (by rw [plan]; rfl)
      | scale dst src => exact call_argument_agrees l r sp 1 dst (by rw [plan]; rfl)
  · have rightReg : reg = 12 := by cases job <;> simpa [rightAddress] using right
    subst reg
    cases job with
    | add dst lhs rhs => exact call_argument_agrees l r sp 2 dst (by rw [plan]; rfl)
    | sub dst lhs rhs => exact call_argument_agrees l r sp 2 dst (by rw [plan]; rfl)
    | mul dst lhs rhs => exact call_argument_agrees l r sp 2 dst (by rw [plan]; rfl)
    | scale dst src => cases right


theorem swap_events_agree {base : Addr} {s t : CPU} {i : Fin 24} {left right : Slot}
    (a : s.pc = base + BitVec.ofNat 64 (prepareOffset i))
    (b : t.pc = base + BitVec.ofNat 64 (prepareOffset i)) (sp : s.reg 2 = t.reg 2)
    (plan : argumentsAt i = ⟨.cswap, [left, right], true⟩) :
    swapEvents i s = swapEvents i t := by
  let l := call_effect base i s a
  let r := call_effect base i t b
  have same : PublicFlow [1#5, 10#5, 11#5] (called i s) (called i t) := by
    refine ⟨l.target.trans r.target.symm, ?_⟩
    intro reg held
    simp only [List.mem_cons, List.not_mem_nil, or_false] at held
    rcases held with rfl | rfl | rfl
    · exact l.link.trans r.link.symm
    · exact call_argument_agrees l r sp 0 left (by rw [plan]; rfl)
    · exact call_argument_agrees l r sp 1 right (by rw [plan]; rfl)
  have checked : (publicPath Crypto.X25519Cswap.RISCV64.code [1#5, 10#5, 11#5]).isSome = true := by decide +kernel
  obtain ⟨_, verified⟩ := Option.isSome_iff_exists.mp checked
  have body := (public_path verified same).1
  unfold swapEvents callEvents
  rw [call_trace_agrees i (a.trans b.symm), body]

theorem symbolic_trace_count (ops : List Crypto.X25519.Invert.RISCV64.Op) (s : CPU) :
    (symbolicTrace ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => simp only [symbolicTrace, List.length_cons, ih]

theorem observed_count (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [observations, List.length_cons, ih]

theorem call_count (i : Fin 24) (s : CPU) : (callEvents i s).length ≤ 5 := by
  unfold callEvents
  rw [symbolic_trace_count, List.length_append, List.length_singleton]
  exact (show ∀ i : Fin 24, (prepare (argumentsAt i)).length + 1 ≤ 5 by decide +kernel) i

theorem field_count (i : Fin 24) (job : Work) (s : CPU) : (fieldEvents i job s).length ≤ 250 := by
  unfold fieldEvents
  rw [List.length_append, observed_count]
  have small : (fieldProgram job).length ≤ 245 := by
    cases job with
    | add => exact (show (fieldProgram (.add .temp .x2 .z2)).length ≤ 245 by decide +kernel)
    | sub => exact (show (fieldProgram (.sub .temp .x2 .z2)).length ≤ 245 by decide +kernel)
    | mul => exact (show (fieldProgram (.mul .temp .x2 .z2)).length ≤ 245 by decide +kernel)
    | scale => exact (show (fieldProgram (.scale .temp .x2)).length ≤ 245 by decide +kernel)
  have extra := call_count i s
  omega

theorem swap_count (i : Fin 24) (s : CPU) : (swapEvents i s).length ≤ 80 := by
  unfold swapEvents
  rw [List.length_append, observed_count]
  have small : Crypto.X25519Cswap.RISCV64.code.length ≤ 75 := by decide +kernel
  have extra := call_count i s
  omega

theorem WorkCalls.paired {base : Addr} {index n : Nat} {s t outA outB : CPU}
    (one : WorkCalls base index n s outA) (two : WorkCalls base index n t outB)
    (pcA : s.pc = base + BitVec.ofNat 64 (workPC index))
    (pcB : t.pc = base + BitVec.ofNat 64 (workPC index))
    (even : base.toNat % 2 = 0) (sp : s.reg 2 = t.reg 2)
    (imA : NativeImages base s) (imB : NativeImages base t) (areaA : InverseArea s) (areaB : InverseArea t) :
    ∃ events, NativePath base s events outA ∧ NativePath base t events outB ∧ events.length ≤ n * 250 := by
  induction one generalizing t outB with
  | nil => cases two; exact ⟨[], .nil _, .nil _, by simp⟩
  | @cons index n s midA outA inside headA spentA tailA ih =>
    cases two with
    | @cons _ _ t midB _ _ headB spentB tailB =>
      let atJob : Fin 18 := ⟨index, inside⟩
      let site := workSite atJob
      let job := workAt atJob
      have startA : s.pc = base + BitVec.ofNat 64 (prepareOffset site) := by
        rw [workPC, dif_pos inside] at pcA
        exact pcA
      have startB : t.pc = base + BitVec.ofNat 64 (prepareOffset site) := by
        rw [workPC, dif_pos inside] at pcB
        exact pcB
      have agree := field_events_agree startA startB sp (work_location atJob).1
      have routeA := call_field_native startA (imA.grants .top even) (imA.fields even) areaA (work_location atJob).1
      have routeB := call_field_native startB (imB.grants .top even) (imB.fields even) areaB (work_location atJob).1
      have program (u : CPU) : execute (fieldProgram job) (called site u) = executeWork site job u := by cases job <;> rfl
      have one : NativePath base s (fieldEvents site job s) midA := (spentA.trans (program s).symm) ▸ routeA
      have two : NativePath base t (fieldEvents site job t) midB := (spentB.trans (program t).symm) ▸ routeB
      have next {u v : CPU} (head : WorkResult base site job u v) :
          v.pc = base + BitVec.ofNat 64 (workPC (index + 1)) := by
        rw [head.ret, BitVec.add_assoc, ← show BitVec.ofNat 64 4 = (4 : Addr) from rfl,
          ← BitVec.ofNat_add, (work_location atJob).2]
      have priorA := headA.saved 2 (by simp [holdsWorkRegister])
      have priorB := headB.saved 2 (by simp [holdsWorkRegister])
      obtain ⟨_, restA, restB, count⟩ := ih tailB (next headA) (next headB)
        (priorA.trans (sp.trans priorB.symm)) (one.images imA) (two.images imB) (areaA.keep one priorA) (areaB.keep two priorB)
      refine ⟨_, one.append restA, ?_, ?_⟩
      · rw [agree]
        exact two.append restB
      · rw [List.length_append]
        have steps := field_count site job s
        omega

theorem SwapPair.paired {base : Addr} {s t outA outB : CPU} {i j : Fin 24} {swapA swapB : Bool}
    (one : SwapPair base i j swapA s outA) (two : SwapPair base i j swapB t outB)
    (pcA : s.pc = base + BitVec.ofNat 64 (prepareOffset i))
    (pcB : t.pc = base + BitVec.ofNat 64 (prepareOffset i)) (even : base.toNat % 2 = 0)
    (sp : s.reg 2 = t.reg 2) (imA : NativeImages base s) (imB : NativeImages base t)
    (areaA : InverseArea s) (areaB : InverseArea t)
    (x : argumentsAt i = ⟨.cswap, [.x2, .x3], true⟩)
    (z : argumentsAt j = ⟨.cswap, [.z2, .z3], true⟩)
    (adjacent : callOffset i + 4 = prepareOffset j) :
    ∃ events, NativePath base s events outA ∧ NativePath base t events outB ∧ events.length ≤ 160 := by
  obtain ⟨aMid, aX, _, aFirst, aFinal⟩ := one.parts
  obtain ⟨bMid, bX, _, bFirst, bFinal⟩ := two.parts
  have firstA : NativePath base s (swapEvents i s) aMid := aFirst ▸ call_swap_native pcA even imA areaA (by decide) x
  have firstB : NativePath base t (swapEvents i t) bMid := bFirst ▸ call_swap_native pcB even imB areaB (by decide) x
  have next {u v : CPU} {selected : Bool} (ran : SwapCall base i .x2 .x3 selected u v) :
      v.pc = base + BitVec.ofNat 64 (prepareOffset j) := by
    rw [ran.ret, BitVec.add_assoc, ← show BitVec.ofNat 64 4 = (4 : Addr) from rfl, ← BitVec.ofNat_add, adjacent]
  have aSP := aX.kept 2 (by simp [holdsWorkRegister])
  have bSP := bX.kept 2 (by simp [holdsWorkRegister])
  have secondA : NativePath base aMid (swapEvents j aMid) outA :=
    aFinal ▸ call_swap_native (next aX) even (firstA.images imA) (areaA.keep firstA aSP) (by decide) z
  have secondB : NativePath base bMid (swapEvents j bMid) outB :=
    bFinal ▸ call_swap_native (next bX) even (firstB.images imB) (areaB.keep firstB bSP) (by decide) z
  refine ⟨_, firstA.append secondA, ?_, ?_⟩
  · rw [swap_events_agree pcA pcB sp x, swap_events_agree (next aX) (next bX) (aSP.trans (sp.trans bSP.symm)) z]
    exact firstB.append secondB
  · rw [List.length_append]
    have first := swap_count i s
    have second := swap_count j aMid
    omega

end Crypto.X25519.Ladder.RISCV64
