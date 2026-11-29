import Proofs.HKDFSHA256.RISCV64ExpandOutputCode
import Proofs.HKDFSHA256.RISCV64ExpandSeed
import Proofs.HMACSHA256.RISCV64FinishTrace

namespace Crypto.HKDFSHA256.RISCV64

open Crypto.RISCV64
open Crypto.HMACSHA256.RISCV64 (runOpsEvents routineAddress)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

private theorem key_args_events (s : CPU) :
    runOpsEvents expandKeyCode s = fetchEvents s.pc [(0,2), (2,2), (4,4)] := by
  simp (config := {decide := true}) [expandKeyCode, fetchEvents, runOpsEvents, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.width,
    Crypto.RISCV64.Op.accesses, Instruction.step, BitVec.add_assoc]

theorem key_args_agree {s t : CPU} (pc : s.pc = t.pc) :
    runOpsEvents expandKeyCode s = runOpsEvents expandKeyCode t := by
  rw [key_args_events, key_args_events, pc]

private theorem info_args_events (s : CPU) : runOpsEvents infoCode s =
    [[.fetch s.pc 4, .read (s.reg 18#5 + 8#64) .double]] ++ fetchEvents s.pc [(4,2), (6,4), (10,2)] := by
  simp (config := {decide := true}) [infoCode, fetchEvents, runOpsEvents, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.width,
    Crypto.RISCV64.Op.accesses, Instruction.step, Width.load, BitVec.add_assoc]

theorem info_args_agree {s t : CPU} (pc : s.pc = t.pc) (info : s.reg 18#5 = t.reg 18#5) :
    runOpsEvents infoCode s = runOpsEvents infoCode t := by
  rw [info_args_events, info_args_events, pc, info]

private theorem seed_header_events (s : CPU) : runOpsEvents seedHeaderCode s =
    [[.fetch s.pc 2], [.fetch (s.pc + 2#64) 4, .write (s.reg 20#5 + 8#64) .double],
     [.fetch (s.pc + 6#64) 4, .write (s.reg 20#5 + 16#64) .double],
     [.fetch (s.pc + 10#64) 4, .read (s.reg 19#5) .double], [.fetch (s.pc + 14#64) 2],
     [.fetch (s.pc + 16#64) 4, .write (s.reg 19#5 + 8#64) .double]] := by
  simp (config := {decide := true}) [seedHeaderCode, runOpsEvents, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.width,
    Crypto.RISCV64.Op.accesses, Instruction.step, Width.load, Width.store,
    reg_put, reg_write, reg_advance, BitVec.add_assoc]

private theorem seed_register_events (s : CPU) : runOpsEvents seedRegisterCode s =
    fetchEvents s.pc [(0,2),(2,2),(4,4),(8,4),(12,4),(16,2),(18,4),(22,2),(24,4),(28,2),(30,4)] := by
  simp (config := {decide := true}) [seedRegisterCode, fetchEvents, runOpsEvents, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.width,
    Crypto.RISCV64.Op.accesses, Instruction.step, BitVec.add_assoc]

theorem seed_agree {s t : CPU} (pc : s.pc = t.pc) (scratch : s.reg 19#5 = t.reg 19#5)
    (output : s.reg 20#5 = t.reg 20#5) :
    runOpsEvents seedHeaderCode s ++ runOpsEvents seedRegisterCode (seedHeaderState s) =
      runOpsEvents seedHeaderCode t ++ runOpsEvents seedRegisterCode (seedHeaderState t) := by
  rw [seed_header_events, seed_header_events, pc, scratch, output, seed_register_events, seed_register_events]
  have next : (seedHeaderState s).pc = (seedHeaderState t).pc := congrArg (· + 20#64) pc
  rw [next]

private theorem tag_events (s : CPU) : runOpsEvents tagCode s =
    [[.fetch s.pc 4], [.fetch (s.pc + 4#64) 2], [.fetch (s.pc + 6#64) 4, .write (tagAddress s) .byte],
     [.fetch (s.pc + 10#64) 2], [.fetch (s.pc + 12#64) 4]] := by
  simp (config := {decide := true}) [tagCode, tagAddress, runOpsEvents, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.width,
    Crypto.RISCV64.Op.accesses, Instruction.step, Width.store,
    reg_put, reg_write, reg_advance, BitVec.add_assoc]

private theorem headers_events (s : CPU) (first : Bool) :
    runOpsEvents (if first then firstHeaderCode else laterHeaderCode) s =
      (if first then
        [[.fetch s.pc 4], [.fetch (s.pc + 4#64) 4, .write (s.reg 19#5 + 16#64) .double],
         [.fetch (s.pc + 8#64) 4], [.fetch (s.pc + 12#64) 4, .write (s.reg 19#5 + 24#64) .double],
         [.fetch (s.pc + 16#64) 4], [.fetch (s.pc + 20#64) 2]]
      else
        [[.fetch s.pc 2], [.fetch (s.pc + 2#64) 4, .write (s.reg 19#5 + 16#64) .double],
         [.fetch (s.pc + 6#64) 4], [.fetch (s.pc + 10#64) 4, .write (s.reg 19#5 + 24#64) .double]]) := by
  cases first <;> simp (config := {decide := true}) [firstHeaderCode, laterHeaderCode, runOpsEvents,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.width, Crypto.RISCV64.Op.accesses, Instruction.step, Width.store,
    reg_put, reg_advance, reg_write, BitVec.add_assoc]

private theorem previous_events (s : CPU) : runOpsEvents previousCode s =
    ((List.range 4).flatMap fun i =>
      [[.fetch (s.pc + BitVec.ofNat 64 (6 * i)) 2, .read (s.reg 2#5 + BitVec.ofNat 64 (64 + 8 * i)) .double],
       [.fetch (s.pc + BitVec.ofNat 64 (6 * i + 2)) 4, .write (s.reg 19#5 + BitVec.ofNat 64 (96 + 8 * i)) .double]]) ++
    [[.fetch (s.pc + 24#64) 4]] := by
  have range : List.range 4 = [0,1,2,3] := by decide
  rw [range]
  simp (config := {decide := true}) [previousCode, runOpsEvents, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.width,
    Crypto.RISCV64.Op.accesses, Instruction.step, Width.load, Width.store, reg_put, reg_advance, reg_write, BitVec.add_assoc]

theorem loop_agree {s t : CPU} (pc : s.pc = t.pc) :
    runOpsEvents loopCode s = runOpsEvents loopCode t := by
  change [[Access.fetch s.pc 4]] = [[Access.fetch t.pc 4]]
  rw [pc]

theorem tag_agree {s t : CPU} (pc : s.pc = t.pc)
    (scratch : s.reg 19#5 = t.reg 19#5) (info : s.reg 23#5 = t.reg 23#5) :
    runOpsEvents tagCode s = runOpsEvents tagCode t := by
  rw [tag_events, tag_events, pc]
  have tag : tagAddress s = tagAddress t := by
    unfold tagAddress
    rw [show s.reg 19 = t.reg 19 from scratch, show s.reg 23 = t.reg 23 from info]
  rw [tag]

theorem headers_agree {s t : CPU} (first : Bool) (pc : s.pc = t.pc)
    (scratch : s.reg 19#5 = t.reg 19#5) :
    runOpsEvents (if first then firstHeaderCode else laterHeaderCode) s =
      runOpsEvents (if first then firstHeaderCode else laterHeaderCode) t := by
  rw [headers_events, headers_events, pc, scratch]

theorem previous_agree {s t : CPU} (pc : s.pc = t.pc)
    (sp : s.reg 2#5 = t.reg 2#5) (scratch : s.reg 19#5 = t.reg 19#5) :
    runOpsEvents previousCode s = runOpsEvents previousCode t := by
  rw [previous_events, previous_events, pc, sp, scratch]

private theorem finish_args_events (s : CPU) : runOpsEvents finishCallCode s =
    fetchEvents s.pc [(0,4),(4,2),(6,2),(8,4)] := by
  simp (config := {decide := true}) [finishCallCode, fetchEvents, runOpsEvents,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.width, Crypto.RISCV64.Op.accesses, Instruction.step, BitVec.add_assoc]

theorem finish_args_agree {s t : CPU} (pc : s.pc = t.pc) :
    runOpsEvents finishCallCode s = runOpsEvents finishCallCode t := by rw [finish_args_events, finish_args_events, pc]

theorem output_amount_agree {s t : CPU} (pc : s.pc = t.pc) :
    runOpsEvents amountCode s = runOpsEvents amountCode t := by
  have events (state : CPU) : runOpsEvents amountCode state = fetchEvents state.pc [(0,4),(4,4),(8,4)] := by
    simp (config := {decide := true}) [fetchEvents, amountCode, runOpsEvents, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.width,
      Crypto.RISCV64.Op.accesses, Instruction.step, BitVec.add_assoc]
  rw [events, events, pc]

theorem output_cap_agree {s t : CPU} (pc : s.pc = t.pc) :
    runOpsEvents capAmountCode s = runOpsEvents capAmountCode t := by
  change [[Access.fetch s.pc 2]] = [[Access.fetch t.pc 2]]
  rw [pc]

theorem output_args_agree {s t : CPU} (pc : s.pc = t.pc) :
    runOpsEvents outputAddressesCode s = runOpsEvents outputAddressesCode t := by
  change [[Access.fetch s.pc 4], [Access.fetch (s.pc + 4#64) 4]] =
    [[Access.fetch t.pc 4], [Access.fetch (t.pc + 4#64) 4]]
  rw [pc]

theorem counter_step_agree {s t : CPU} (pc : s.pc = t.pc) :
    runOpsEvents stepCode s = runOpsEvents stepCode t := by
  have events (state : CPU) : runOpsEvents stepCode state = fetchEvents state.pc [(0,4),(4,2),(6,2)] := by
    simp (config := {decide := true}) [fetchEvents, stepCode, runOpsEvents, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.width,
      Crypto.RISCV64.Op.accesses, Instruction.step, BitVec.add_assoc]
  rw [events, events, pc]

end Crypto.HKDFSHA256.RISCV64
