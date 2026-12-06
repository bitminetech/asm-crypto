import Proofs.AES128GCMAD.RISCVPublicHash
import Proofs.AES128GCMAD.RISCVReject
import Proofs.AES128GCMAE.RISCVBoundaryTiming

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.AES128CTR.RISCV64 (Op observations observations_append run_core public_fragment)
open Crypto.AES128GCMAE.RISCV64 (wrapperPC wrapper_pc_plus wrapperEnterCode wrapperEnter wrapper_enter_effect
  wrapperStack wrapperOutputCapacity)
open Crypto.Poly1305.RISCV64 (PublicFlow flow_fragment scalar)

private theorem observations_core (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    observations (ops.map Op.core) s = Crypto.Poly1305.RISCV64.observations ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    change op.accesses s :: observations (rest.map Op.core) (op.step s) =
      op.accesses s :: Crypto.Poly1305.RISCV64.observations rest (op.step s)
    rw [ih]

private theorem stack_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    PublicFlow [2#5] s t :=
  ⟨pc, fun r use => by
    have this : r = 2#5 := by simpa using use
    rwa [this]⟩

private def readCore : List Crypto.Poly1305.RISCV64.Op :=
  let instruction := Crypto.Poly1305.RISCV64.scalar
  [instruction (.add 9 0 10) 2, instruction (.add 18 0 11) 2, instruction (.add 19 0 12) 2, instruction (.add 20 0 13) 2,
   instruction (.add 21 0 14) 2, instruction (.addi 10 0 3) 2,
   instruction (.load .double 22 19 16) 4, instruction (.addi 6 0 16) 2]

private theorem entered_reg (s : CPU) (r : Reg) (other : r ≠ 2#5) :
    (wrapperEnter s).reg r = s.reg r := by
  obtain ⟨regs, _, _⟩ := wrapper_enter_effect s
  unfold CPU.reg
  rw [show (wrapperEnter s).regs = _ from regs]
  change (s.put 2#5 (wrapperStack s)).reg r = s.reg r
  rw [Crypto.RISCV64.reg_put, if_neg other]
  split
  · rename_i zero
    rw [zero, Crypto.RISCV64.reg_zero]
  · rfl

set_option maxRecDepth 11000 in
theorem short_events_public {base : Addr} (a b : Invocation base) (same : SamePublic a b) :
    shortEvents a.cpu = shortEvents b.cpu := by
  have pc := a.pc.trans b.pc.symm
  have enter := (flow_fragment (ops := wrapperEnterCode) (after := []) (by decide +kernel)
    (stack_public pc (same.registers 2#5 (by decide)))).1
  have flow : PublicFlow [0#5, 12#5] (wrapperEnter a.cpu) (wrapperEnter b.cpu) := by
    obtain ⟨_, _, posA⟩ := wrapper_enter_effect a.cpu
    obtain ⟨_, _, posB⟩ := wrapper_enter_effect b.cpu
    refine ⟨posA.trans ((congrArg (· + 56#64) pc).trans posB.symm), ?_⟩
    intro r use
    simp only [List.mem_cons, List.not_mem_nil, or_false] at use
    have different : r ≠ 2#5 := by rcases use with rfl | rfl <;> decide
    rw [entered_reg _ _ different, entered_reg _ _ different]
    rcases use with rfl | rfl
    · exact rfl
    · exact same.registers _ (by decide)
  have read := (flow_fragment (ops := readCore) (after := []) (by decide +kernel) flow).1
  have branch : observations [checkSealed] (readSealed a.cpu) = observations [checkSealed] (readSealed b.cpu) := by
    change [[Access.fetch (readSealed a.cpu).pc 4]] = [[Access.fetch (readSealed b.cpu).pc 4]]
    rw [(read_sealed_effect a).pc, (read_sealed_effect b).pc]
  unfold shortEvents entryCode
  simp only [observations_append, run_core, ← show ∀ s, Crypto.Poly1305.RISCV64.execute wrapperEnterCode s = wrapperEnter s from fun _ => rfl,
    observations_core, enter, branch]
  rw [show readSealedArgs = readCore.map Op.core from rfl, observations_core, observations_core]
  have direct : Crypto.Poly1305.RISCV64.observations readCore (Crypto.Poly1305.RISCV64.execute wrapperEnterCode a.cpu) =
      Crypto.Poly1305.RISCV64.observations readCore (Crypto.Poly1305.RISCV64.execute wrapperEnterCode b.cpu) := read
  rw [direct]

set_option maxRecDepth 11000 in
theorem capacity_events_public {base : Addr} (a b : Invocation base) (same : SamePublic a b)
    (tagA : 16 ≤ a.sealed.bytes.size) (tagB : 16 ≤ b.sealed.bytes.size) :
    capacityEvents a.cpu = capacityEvents b.cpu := by
  have good (call : Invocation base) (tag : 16 ≤ call.sealed.bytes.size) :
      (checkSealed.step (readSealed call.cpu)).pc = wrapperPC base 0x4e := by
    have hd := read_sealed_effect call
    have step : checkSealed.step (readSealed call.cpu) = (readSealed call.cpu).advance 4 := by
      rw [checkSealed, branch_step, hd.tag, hd.count, input_count call]
      exact if_neg (Nat.not_lt.mpr tag)
    rw [step, Crypto.RISCV64.pc_advance, hd.pc, wrapper_pc_plus]
  have subtract : observations [subtractTag] (checkSealed.step (readSealed a.cpu)) =
      observations [subtractTag] (checkSealed.step (readSealed b.cpu)) := by
    change [[Access.fetch (checkSealed.step (readSealed a.cpu)).pc 4]] =
      [[Access.fetch (checkSealed.step (readSealed b.cpu)).pc 4]]
    rw [good a tagA, good b tagB]
  have headA := (seal_header_native a tagA).2
  have headB := (seal_header_native b tagB).2
  have live := work_public same headA.work headB.work
  have flow : PublicFlow [0#5, 21#5] (afterTagLength a.cpu) (afterTagLength b.cpu) := by
    refine ⟨headA.pc.trans headB.pc.symm, ?_⟩
    intro r held
    simp only [List.mem_cons, List.not_mem_nil, or_false] at held
    rcases held with rfl | rfl
    · exact public_zero _ _
    · exact live.output
  have capacity := (public_fragment (ops := readCapacityArgs) (selected := []) (by decide +kernel) flow).1
  change (shortEvents a.cpu ++ observations [subtractTag] (checkSealed.step (readSealed a.cpu))) ++
      observations readCapacityArgs (afterTagLength a.cpu) =
    (shortEvents b.cpu ++ observations [subtractTag] (checkSealed.step (readSealed b.cpu))) ++
      observations readCapacityArgs (afterTagLength b.cpu)
  rw [short_events_public a b same, subtract, capacity]

set_option maxRecDepth 11000 in
theorem capacity_tail_public {base : Addr} (a b : Invocation base) (same : SamePublic a b)
    (tagA : 16 ≤ a.sealed.bytes.size) (tagB : 16 ≤ b.sealed.bytes.size) (below : Bool) :
    smallTail (afterOutputHeader a.cpu) below = smallTail (afterOutputHeader b.cpu) below := by
  have headA := (read_capacity_native a tagA).2
  have headB := (read_capacity_native b tagB).2
  have guards : observations [checkCapacity] (afterOutputHeader a.cpu) =
      observations [checkCapacity] (afterOutputHeader b.cpu) := by
    change [[Access.fetch (afterOutputHeader a.cpu).pc 4]] =
      [[Access.fetch (afterOutputHeader b.cpu).pc 4]]
    rw [headA.pc, headB.pc]
  have position (call : Invocation base) (header : CapacityHeader call (afterOutputHeader call.cpu)) :
      (afterCapacityCheck call.cpu).pc =
        wrapperPC base 0x5a + (if (wrapperOutputCapacity call.cpu).toNat < 24 then 0x21e#64 else 4#64) := by
    unfold afterCapacityCheck checkCapacity
    rw [branch_step, header.value, header.minimum]
    simp only [BitVec.reduceToNat]
    split <;> simp only [Crypto.RISCV64.pc_advance, header.pc]
  have contents : observations [subtractHeader, checkCount] (afterCapacityCheck a.cpu) =
      observations [subtractHeader, checkCount] (afterCapacityCheck b.cpu) := by
    change [[Access.fetch (afterCapacityCheck a.cpu).pc 4], [Access.fetch ((afterCapacityCheck a.cpu).pc + 4#64) 4]] =
      [[Access.fetch (afterCapacityCheck b.cpu).pc 4], [Access.fetch ((afterCapacityCheck b.cpu).pc + 4#64) 4]]
    rw [position a headA, position b headB, same.capacity]
  unfold smallTail
  rw [guards]
  change _ ++ (if below then [] else observations _ (afterCapacityCheck a.cpu)) =
    _ ++ (if below then [] else observations _ (afterCapacityCheck b.cpu))
  rw [contents]

theorem guard_events_public {base : Addr} (a b : Invocation base) (same : SamePublic a b)
    (tagA : 16 ≤ a.sealed.bytes.size) (tagB : 16 ≤ b.sealed.bytes.size) :
    guardEvents a.cpu = guardEvents b.cpu := by
  change capacityEvents a.cpu ++ smallTail (afterOutputHeader a.cpu) false =
    capacityEvents b.cpu ++ smallTail (afterOutputHeader b.cpu) false
  rw [capacity_events_public a b same tagA tagB, capacity_tail_public a b same tagA tagB]

theorem public_return {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations returnCode s = observations returnCode t :=
  Crypto.AES128GCMAE.RISCV64.return_public pc sp

end Crypto.AES128GCMAD.RISCV64
