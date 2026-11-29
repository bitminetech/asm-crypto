import Proofs.HKDFSHA256.Code
import Proofs.HKDFSHA256.Reference
import Proofs.HMACSHA256.RISCV64EntryResources

namespace Crypto.HKDFSHA256.RISCV64

open Crypto.RISCV64
open Crypto.HMACSHA256.RISCV64 (decodeRange runOps routineAddress entry
  ProgramExecution RoutineGrant RangeReady runOpsEvents localBodies linked_ready_range_executes
  routine_readonly_of_exec fetch_of_grant)

private abbrev HmacOp := Crypto.HMACSHA256.RISCV64.Op

def extractStack (s : CPU) : Addr := s.reg 2#5 - 16#64

def extractCallee (base : Addr) (s : CPU) : CPU :=
  let stack := extractStack s
  let saved := s.mem.write64 stack (s.reg 1#5)
  { ((s.put 2#5 stack).put 1#5 (routineAddress base extract + 8#64)).write saved with
    pc := routineAddress base entry }

def extractReturn (s : CPU) : CPU :=
  let link := s.mem.read64 (s.reg 2#5)
  { (s.put 1#5 link).put 2#5 (s.reg 2#5 + 16#64) with pc := link &&& ~~~1#64 }

def extractEntryCode : List HmacOp := [
  .scalar ⟨.addi 2 2 (-16#64), 2⟩,
  .scalar ⟨.store .double 1 2 0, 2⟩,
  .jal 1 (-308#64)]

def extractReturnCode : List HmacOp := [
  .scalar ⟨.load .double 1 2 0, 2⟩,
  .scalar ⟨.addi 2 2 16#64, 2⟩,
  .scalar ⟨.ret, 2⟩]

theorem extractEntry_decoded : decodeRange extract 0 3 = some extractEntryCode := by
  decide +kernel

theorem extractReturn_decoded : decodeRange extract 8 3 = some extractReturnCode := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem extract_enter (base : Addr) (s : CPU) (pc : s.pc = routineAddress base extract) :
    runOps extractEntryCode s = extractCallee base s := by
  cases s with
  | mk rip regs mem =>
    change rip = routineAddress base extract at pc
    subst rip
    simp (config := {decide := true}) [extractEntryCode, runOps, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Width.store,
      CPU.advance, CPU.write, extractCallee, extractStack, BitVec.sub_eq_add_neg,
      routineAddress, entry, extract, BitVec.add_assoc, CPU.put, CPU.reg]

set_option maxRecDepth 8192 in
theorem extract_leave (s : CPU) : runOps extractReturnCode s = extractReturn s := by
  simp (config := {decide := true}) [extractReturnCode, runOps, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Width.load,
    extractReturn, CPU.advance, CPU.write, CPU.put, CPU.reg, BitVec.add_assoc]

private theorem extract_local : extract ∈ localBodies := by
  simp [localBodies]

private theorem fetch_permission {base : Addr} {m : Memory}
    (code : RoutineGrant base extract m) (off width : Nat)
    (fits : off + width ≤ extract.image.size) (aligned : off % 2 = 0) :
    (Access.fetch (routineAddress base extract + BitVec.ofNat 64 off) width).permitted m = true :=
  fetch_of_grant code.aligned fits aligned code.executable

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem extract_prefix_fetched (base : Addr) (s : CPU)
    (pc : s.pc = routineAddress base extract)
    (code : RoutineGrant base extract s.mem)
    (aligned : (extractStack s).toNat % 8 = 0)
    (write : s.mem.canWrite (extractStack s) 8 = true) :
    ProgramExecution base s (runOpsEvents extractEntryCode s) (extractCallee base s) := by
  have fetch0 : (Access.fetch (routineAddress base extract) 2).permitted s.mem = true := by
    simpa using fetch_permission code 0 2 (by decide) (by decide)
  have fetch2 := fetch_permission code 2 2 (by decide) (by decide)
  have fetch4 := fetch_permission code 4 4 (by decide) (by decide)
  have save : (Access.write (extractStack s) .double).permitted s.mem = true := by
    simp [Access.permitted, Width.bytes, aligned, write]
  have saveAt : (Access.write (s.reg 2#5 + 18446744073709551600#64) .double).permitted s.mem = true := by
    simpa only [extractStack, BitVec.sub_eq_add_neg] using save
  have range : RangeReady extract base s.mem 0 s extractEntryCode := by
    have decoded0 : Crypto.HMACSHA256.RISCV64.decodeAt extract 0 =
      some (.scalar ⟨.addi 2 2 (-16#64), 2⟩) := by decide +kernel
    have decoded2 : Crypto.HMACSHA256.RISCV64.decodeAt extract 2 =
      some (.scalar ⟨.store .double 1 2 0, 2⟩) := by decide +kernel
    have decoded4 : Crypto.HMACSHA256.RISCV64.decodeAt extract 4 =
      some (.jal 1 (-308#64)) := by decide +kernel
    simp (config := {decide := true}) [RangeReady, extractEntryCode, pc,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.width, Instruction.step, Crypto.RISCV64.Op.accesses,
      decoded0, decoded2, decoded4, BitVec.add_assoc, Width.store, extractStack,
      fetch0, fetch2, fetch4, saveAt, reg_put]
  rw [← extract_enter base s pc]
  exact linked_ready_range_executes extract base 0 s extractEntryCode extract_local code.loaded
    (routine_readonly_of_exec code.executable) range

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem extract_suffix_fetched (base : Addr) (s : CPU)
    (pc : s.pc = routineAddress base extract + 8#64)
    (code : RoutineGrant base extract s.mem)
    (aligned : (s.reg 2#5).toNat % 8 = 0) (read : s.mem.canRead (s.reg 2#5) 8 = true) :
    ProgramExecution base s (runOpsEvents extractReturnCode s) (extractReturn s) := by
  have fetch8 := fetch_permission code 8 2 (by decide) (by decide)
  have fetch10 := fetch_permission code 10 2 (by decide) (by decide)
  have fetch12 := fetch_permission code 12 2 (by decide) (by decide)
  have load : (Access.read (s.reg 2#5) .double).permitted s.mem = true := by
    simp [Access.permitted, Width.bytes, aligned, read]
  have range : RangeReady extract base s.mem 8 s extractReturnCode := by
    have decoded8 : Crypto.HMACSHA256.RISCV64.decodeAt extract 8 =
      some (.scalar ⟨.load .double 1 2 0, 2⟩) := by decide +kernel
    have decoded10 : Crypto.HMACSHA256.RISCV64.decodeAt extract 10 =
      some (.scalar ⟨.addi 2 2 16#64, 2⟩) := by decide +kernel
    have decoded12 : Crypto.HMACSHA256.RISCV64.decodeAt extract 12 =
      some (.scalar ⟨.ret, 2⟩) := by decide +kernel
    simp (config := {decide := true}) [RangeReady, extractReturnCode, pc,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.width, Instruction.step, Crypto.RISCV64.Op.accesses,
      decoded8, decoded10, decoded12, BitVec.add_assoc, Width.load,
      fetch8, fetch10, fetch12, load, reg_put]
  rw [← extract_leave s]
  exact linked_ready_range_executes extract base 8 s extractReturnCode extract_local code.loaded
    (routine_readonly_of_exec code.executable) range

end Crypto.HKDFSHA256.RISCV64
