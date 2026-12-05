import Proofs.BlsFpSignBit.X86Fragment
import Proofs.BlsFpToBytes.X86Trace

namespace Crypto.BlsFpSignBit.X86_64

open X86
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute relative fromReg)
open Crypto.HMACSHA256.X86_64 (localAccesses rangeEvents staticEvents rangeAddresses returnCode)
open Crypto.X86_64 (Event dataAccesses operandAccess)
open Crypto.BlsFpCanonical.X86_64 (stack)
open Crypto.Poly1305.X86_64 (saveWord)
open Crypto.P256.ModAdd.X86_64 (step_sub_operand step_sbb_operand)

abbrev prefixEvents := Crypto.BlsFpToBytes.X86_64.prefixEvents

theorem prefix_events (s : Cpu) (live : s.ms = none) :
    observations beforeCall s = prefixEvents s.rip (stack s) :=
  Crypto.BlsFpToBytes.X86_64.prefix_events s live

def differenceAccesses (pool sp : Val) : List (List DataAccess) :=
  ([0, 1, 2, 3, 4, 5] : List Nat).flatMap fun i =>
    [[⟨false, pool + BitVec.ofNat 64 (8 * i), 8⟩], [⟨false, sp + BitVec.ofNat 64 (8 * i), 8⟩]]

def compareAccesses (sp : Val) : List (List DataAccess) :=
  ([0, 1, 2, 3, 4, 5] : List Nat).map fun i => [⟨false, sp + BitVec.ofNat 64 (8 * i), 8⟩]

def emitAccesses (out : Val) : List (List DataAccess) := [[], [], [⟨true, out, 8⟩]]

private abbrev Limb := (GPR × Nat) × Nat
private def limbPlan : List Limb := (lanes.zip nextLoads).zipIdx

private def diffPair (item : Limb) : List Instr :=
  [readModulus item.1.1 item.1.2 item.2, subtractLimb item.1.1 item.2]

private def pairEvents (item : Limb) (pc sp : Val) : List Event :=
  let offset := BitVec.ofNat 64 (8 * item.2)
  let address := pc + 7#64 + BitVec.ofInt 64 (x86ModulusDelta + 8 * item.2 - item.1.2)
  [(pc, readModulus item.1.1 item.1.2 item.2, [⟨false, address, 8⟩]),
   (pc + 7#64, subtractLimb item.1.1 item.2, [⟨false, sp + offset, 8⟩])]

private def differenceTrace : List Limb → Val → Val → List Event
  | [], _, _ => []
  | item :: rest, pc, sp => pairEvents item pc sp ++
      differenceTrace rest (pc + 7#64 + BitVec.ofNat 64 (subtractLimb item.1.1 item.2).len) sp

private theorem minus_frame (s : Cpu) (r : GPR) (i : Nat) (live : s.ms = none) (other : r ≠ .rsp) :
    let next := step (subtractLimb r i) s
    next.rip = s.rip + BitVec.ofNat 64 (subtractLimb r i).len ∧ stack next = stack s ∧ next.ms = none := by
  by_cases zero : i = 0 <;>
    simp (config := {decide := true}) [subtractLimb, zero, step_sub_operand, step_sbb_operand, stack, live,
      Cpu.readOperand, Cpu.readMem, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Regs.get_set_ne, other]

private theorem pair_facts (item : Limb) (s : Cpu) (live : s.ms = none) (other : item.1.1 ≠ .rsp) :
    let next := execute (diffPair item) s
    observations (diffPair item) s = pairEvents item s.rip (stack s) ∧
      next.rip = s.rip + 7#64 + BitVec.ofNat 64 (subtractLimb item.1.1 item.2).len ∧
      stack next = stack s ∧ next.ms = none := by
  let afterLoad := step (readModulus item.1.1 item.1.2 item.2) s
  have loaded := read_modulus_effect s item.1.1 item.1.2 item.2 live
  have pc : afterLoad.rip = s.rip + 7#64 := congrArg Cpu.rip loaded
  have sp : stack afterLoad = stack s := by
    unfold stack
    exact (congrArg (fun t : Cpu => t.regs.get .rsp) loaded).trans
      (Regs.get_set_ne s.regs item.1.1 .rsp _ other)
  have active : afterLoad.ms = none := (congrArg Cpu.ms loaded).trans live
  obtain ⟨ip, stackAfter, alive⟩ := minus_frame afterLoad item.1.1 item.2 active other
  refine ⟨?_, ?_, stackAfter.trans sp, alive⟩
  · have load_observed :
        (localAccesses s (readModulus item.1.1 item.1.2 item.2)).getD [] =
          [⟨false, s.rip + 7#64 + BitVec.ofInt 64 (x86ModulusDelta + 8 * item.2 - item.1.2), 8⟩] := by
      simp [readModulus, localAccesses, dataAccesses, operandAccess, relative, Ea.addr, Ea.offset, Size.bytes]
    have sub_observed (t : Cpu) :
        (localAccesses t (subtractLimb item.1.1 item.2)).getD [] =
          [⟨false, stack t + BitVec.ofNat 64 (8 * item.2), 8⟩] := by
      by_cases zero : item.2 = 0 <;>
        simp [subtractLimb, zero, localAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes, stack]
    change [(s.rip, _, (localAccesses s _).getD []),
      (afterLoad.rip, _, (localAccesses afterLoad _).getD [])] = _
    rw [load_observed, sub_observed, pc, sp]
    rfl
  · exact ip.trans (congrArg (· + BitVec.ofNat 64 (subtractLimb item.1.1 item.2).len) pc)

private theorem traced_pairs (items : List Limb) (s : Cpu) (live : s.ms = none)
    (safe : ∀ item ∈ items, item.1.1 ≠ .rsp) :
    observations (items.flatMap diffPair) s = differenceTrace items s.rip (stack s) := by
  induction items generalizing s with
  | nil => rfl
  | cons item rest ih =>
    obtain ⟨trace, pc, sp, active⟩ := pair_facts item s live (safe _ List.mem_cons_self)
    rw [List.flatMap_cons, observations_append, trace,
      ih _ active (fun x hit => safe x (List.mem_cons_of_mem _ hit)), pc, sp]
    rfl

set_option maxRecDepth 14000 in
set_option maxHeartbeats 6500000 in
private theorem difference_events (s : Cpu) (live : s.ms = none) :
    observations difference s = staticEvents s.rip difference (differenceAccesses (modulusPointer s) (stack s)) := by
  have shape : difference = limbPlan.flatMap diffPair := rfl
  rw [shape, traced_pairs _ _ live (by decide +kernel), modulusPointer_bits]
  simp (config := {decide := true}) [differenceTrace, limbPlan, diffPair, pairEvents, lanes, nextLoads,
    differenceAccesses, staticEvents, rangeAddresses, List.zipIdx, subtractLimb, readModulus,
    x86ModulusDelta, BitVec.add_assoc]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
private theorem compare_events (s : Cpu) (live : s.ms = none) :
    observations compare s = staticEvents s.rip compare (compareAccesses (stack s)) := by
  simp (config := {decide := true}) [observations, rangeEvents, staticEvents, rangeAddresses, compare,
    compareAccesses, lanes, List.zipIdx, subtractLimb, step_sub_operand, step_sbb_operand, localAccesses,
    dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes, Regs.get_set_ne, stack, live,
    Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.readOperand, Cpu.readMem, Value.writeView_q, Value.trunc_q,
    BitVec.add_assoc]

private theorem emit_events (s : Cpu) (live : s.ms = none) :
    observations [readBorrow, widenBorrow, emit] s =
      staticEvents s.rip [readBorrow, widenBorrow, emit] (emitAccesses (s.regs.get .rbx)) := by
  let low := step readBorrow s
  have stepLow := step_setcc_reg (s := s) (len := 3) .b .rax live
  have active : low.ms = none := by
    change (step ⟨.setcc .b (.reg .rax), 3⟩ s).ms = none
    rw [stepLow]
    exact live
  have stepHigh := step_movx (s := low) (len := 3) .zero .d .b .rax .rax active
  let high := step widenBorrow low
  have lowPC : low.rip = s.rip + 3#64 := congrArg Cpu.rip stepLow
  have highPC : high.rip = s.rip + 6#64 := by
    have advanced : high.rip = low.rip + 3#64 := congrArg Cpu.rip stepHigh
    rw [advanced, lowPC, BitVec.add_assoc]
    rfl
  have lowOut : low.regs.get .rbx = s.regs.get .rbx :=
    (congrArg (fun t : Cpu => t.regs.get .rbx) stepLow).trans
      (Regs.get_set_ne s.regs .rax .rbx _ (by decide))
  have highOut : high.regs.get .rbx = s.regs.get .rbx :=
    ((congrArg (fun t : Cpu => t.regs.get .rbx) stepHigh).trans
      (Regs.get_set_ne low.regs .rax .rbx _ (by decide))).trans lowOut
  have wrote : (localAccesses high emit).getD [] = [⟨true, high.regs.get .rbx, 8⟩] := by
    simp [emit, saveWord, localAccesses, dataAccesses, operandAccess, fromReg, Ea.addr, Ea.offset, Size.bytes]
  change [(s.rip, readBorrow, []), (low.rip, widenBorrow, []), (high.rip, emit, (localAccesses high emit).getD [])] = _
  rw [lowPC, highPC, wrote, highOut]
  simp [staticEvents, rangeAddresses, emitAccesses, readBorrow, widenBorrow, emit, saveWord, BitVec.add_assoc]

abbrev returnEvents := Crypto.BlsFpCanonical.X86_64.suffixEvents

theorem return_events (s : Cpu) (live : s.ms = none) :
    observations (returnCode 56 4) s = returnEvents s.rip (stack s) :=
  Crypto.BlsFpCanonical.X86_64.tail_events s live

def suffixEvents (pc sp out : Val) : List Event :=
  staticEvents pc difference (differenceAccesses (pc + 68102#64) sp) ++
    (staticEvents (pc + 71#64) compare (compareAccesses sp) ++
     staticEvents (pc + 100#64) [readBorrow, widenBorrow, emit] (emitAccesses out)) ++
    returnEvents (pc + 109#64) sp

set_option maxRecDepth 15000 in
theorem suffix_events (s : Cpu) (live : s.ms = none) (sign : SignFacts s) :
    observations afterCall s = suffixEvents s.rip (stack s) (s.regs.get .rbx) := by
  let sub := execute difference s
  let cmp := execute compare sub
  obtain ⟨_, dframe, dip⟩ := difference_effect s live
  obtain ⟨_, cframe, cip⟩ := compare_effect sub dframe.live
  have frame := dframe.trans cframe
  have split : afterCall = signCode ++ returnCode 56 4 := by
    simp only [afterCall, signCode, List.append_assoc]
  unfold suffixEvents
  rw [split, observations_append, show execute signCode s = signed s from rfl, return_events _ sign.live,
    sign.pc, show stack (signed s) = stack s from sign.stack]
  unfold signCode
  rw [observations_append, difference_events _ live, observations_append,
    compare_events _ dframe.live, emit_events _ frame.live,
    show sub.rip = _ from dip, show cmp.rip = sub.rip + 29#64 from cip,
    show sub.rip = _ from dip, show stack sub = stack s from dframe.stack,
    show cmp.regs.get .rbx = s.regs.get .rbx from frame.output, modulusPointer_bits, BitVec.add_assoc]
  rfl

end Crypto.BlsFpSignBit.X86_64
