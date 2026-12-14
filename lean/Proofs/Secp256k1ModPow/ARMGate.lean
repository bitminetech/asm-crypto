import Proofs.Secp256k1ModPow.ARMControl
import Proofs.Secp256k1ModPow.ARMState

namespace Crypto.Secp256k1.ModPow.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.P256.ModAdd.ARM64 (ReadBlock)

structure SameResources (s out : Arm64.State) : Prop where
  memory : out.mem = s.mem
  stack : out.sp = s.sp
  table : out.readReg64 .x21 = s.readReg64 .x21
  exponent : out.readReg64 .x20 = s.readReg64 .x20

theorem Ready.transport {s out : Arm64.State} (before : Ready s) (same : SameResources s out) : Ready out := by
  rcases same with ⟨mem, stack, table, exponent⟩
  constructor
  · rw [stack, exponent, table]; exact before.layout
  · rw [mem, stack]; exact before.baseReads
  · rw [mem, stack]; exact before.accReads
  · rw [mem, table]; exact before.tableReads
  · rw [mem, exponent]; exact before.expReads
  · rw [mem, table]; exact before.inverseRead
  · rw [mem, stack]; exact before.squareReads
  · rw [mem, stack]; exact before.squareWrites
  · rw [mem, stack]; exact before.accWrites
  · simpa only [tableValue, inverseValue, mem, table] using before.modulo
  · simpa only [baseValue, tableValue, mem, stack, table] using before.baseBound
  · simpa only [accValue, tableValue, mem, stack, table] using before.accBound

theorem exponent_read (s : Arm64.State) (bits : Fin 256)
    (read : ReadBlock s.mem (s.readReg64 .x20)) : s.mem.canRead (exponentAddr s bits) 8 = true := by
  have bounded : bits.val / 64 ≤ 3 := by have := bits.isLt; omega
  interval_cases h : bits.val / 64
  · simpa [exponentAddr, h] using read.first
  · simpa [exponentAddr, h] using read.second
  · simpa [exponentAddr, h] using read.third
  · simpa [exponentAddr, h] using read.fourth

def branch (s : Arm64.State) : Arm64.State := execute skip (runDecoded examineBit s)

def branchTaken (s : Arm64.State) : Bool := ((runDecoded examineBit s).readReg64 .x10).getLsbD 0

structure Gate (s out : Arm64.State) (i : Fin 256) : Prop where
  ready : Ready out
  regs : Registers s out
  memory : out.mem = s.mem
  pc : out.pc = if (exponentValue s).testBit i.val then s.pc + 16#64 else s.pc + 36#64
  tested : branchTaken s = (exponentValue s).testBit i.val

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem branch_effect (s : Arm64.State) (i : Fin 256) (r : Ready s)
    (n : s.readReg64 .x22 = BitVec.ofNat 64 i.val) : Gate s (branch s) i := by
  let checked := runDecoded examineBit s
  have see : Inspected s checked i := inspect_effect s i n (exponent_read s i r.expReads)
  have known : branchTaken s = (exponentValue s).testBit i.val := see.value
  have taken := skip_effect checked ((exponentValue s).testBit i.val) see.value
  change Gate s (execute skip checked) i
  rw [taken]
  cases h : (exponentValue s).testBit i.val
  · simp only [Bool.false_eq_true, if_false]
    have next : (checked.setPC (checked.pc + 24#64)).pc = s.pc + 36#64 := by
      change checked.pc + 24#64 = _
      rw [see.pc, BitVec.add_assoc]
      rfl
    refine ⟨r.transport ?_, ?_, see.memory, ?_, known⟩
    · exact ⟨see.memory, see.stack, see.modulus, see.exponent⟩
    · exact ⟨see.stack, see.status, see.destination, see.exponent, see.modulus, see.counter⟩
    · rw [h]; exact next
  · simp only [if_true]
    have next : checked.advancePC.pc = s.pc + 16#64 := by
      change checked.pc + 4#64 = _
      rw [see.pc, BitVec.add_assoc]
      rfl
    refine ⟨r.transport ?_, ?_, see.memory, ?_, known⟩
    · exact ⟨see.memory, see.stack, see.modulus, see.exponent⟩
    · exact ⟨see.stack, see.status, see.destination, see.exponent, see.modulus, see.counter⟩
    · rw [h]; exact next

end Crypto.Secp256k1.ModPow.ARM64
