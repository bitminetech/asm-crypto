import Proofs.KzgCellChallenge.X86RecordLoop
import Proofs.KzgCellChallenge.X86PreparePath
import Proofs.HMACSHA256.X86FrameTrace

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

namespace Crypto.Kzg.CellChallenge.X86_64

open X86
open Crypto.X86_64 (Event dataAccesses operandAccess)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.Kzg.Challenge.X86_64 (move_q move_imm_q load_rip_q lea_q)

structure SamePublic {image : Image} {base : Val} (a b : Invocation image base) : Prop where
  result : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi
  request : a.request.base = b.request.base
  work : a.cpu.regs.get .rdx = b.cpu.regs.get .rdx
  stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp
  link : a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)
  commitments : a.args.commitments.size = b.args.commitments.size
  entries : a.args.entries.size = b.args.entries.size
  table : a.request.table = b.request.table
  commitmentIndices : a.request.commitmentIndices = b.request.commitmentIndices
  cellIndices : a.request.cellIndices = b.request.cellIndices
  cells : a.request.cells = b.request.cells
  proofs : a.request.proofs = b.request.proofs
  pointers : a.request.pointers.toList = b.request.pointers.toList

theorem guard_events_public (loop : Loop) {s t : Cpu} (pc : s.rip = t.rip)
    (sl : s.ms = none) (tl : t.ms = none) : eventsFor loop.guard s = eventsFor loop.guard t := by
  cases loop <;>
    simp (config := {decide := true}) [Loop.guard, eventsFor, observes, localAccesses, dataAccesses,
      operandAccess, step, Cpu.stopped, sl, tl, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.getReg, Cpu.setRip, Cpu.setFlags, pc]

theorem latch_events_public (loop : Loop) {s t : Cpu} (pc : s.rip = t.rip)
    (sl : s.ms = none) (tl : t.ms = none) : eventsFor loop.tailOps s = eventsFor loop.tailOps t := by
  cases loop <;> simp only [Loop.tailOps, eventsFor]
  all_goals simp (disch := first | exact sl | exact tl) only [add_imm_q]
  all_goals simp [observes, localAccesses, dataAccesses, operandAccess, pc]

theorem reset_events_public {s t : Cpu} (pc : s.rip = t.rip) :
    eventsFor resetCode s = eventsFor resetCode t := by
  simp [resetCode, eventsFor, observes, localAccesses, dataAccesses, operandAccess, pc]

theorem arguments_events_public {s t : Cpu} (pc : s.rip = t.rip)
    (request : s.regs.get .rsi = t.regs.get .rsi) (sl : s.ms = none) (tl : t.ms = none) :
    eventsFor arguments s = eventsFor arguments t := by
  simp only [arguments, eventsFor]
  simp (disch := first | exact sl | exact tl) only [move_q, load_effect]
  simp (config := {decide := true}) [loadQ, observes, localAccesses, dataAccesses, operandAccess,
    Ea.addr, Ea.offset, Regs.get_set_ne, Regs.get_set_same, pc, request]

theorem counts_events_public {s t : Cpu} (pc : s.rip = t.rip) (sl : s.ms = none) (tl : t.ms = none) :
    eventsFor countCode s = eventsFor countCode t := by
  simp only [countCode, eventsFor]
  simp (disch := first | exact sl | exact tl | decide | rfl) only [step_imulr]
  simp [observes, localAccesses, dataAccesses, operandAccess, pc]

theorem stores_events_public {s t : Cpu} (pc : s.rip = t.rip)
    (work : s.regs.get .r12 = t.regs.get .r12) (sl : s.ms = none) (tl : t.ms = none) :
    eventsFor countStores s = eventsFor countStores t := by
  simp only [countStores, eventsFor]
  simp (disch := first | exact sl | exact tl) only [store_effect, add_imm_q]
  simp (config := {decide := true}) [storeQ, immediateStore, observes, localAccesses, dataAccesses, operandAccess,
    Ea.addr, Ea.offset, Regs.get_set_ne, Regs.get_set_same, pc, work]

theorem domain_events_public {s t : Cpu} (pc : s.rip = t.rip)
    (work : s.regs.get .r12 = t.regs.get .r12) (sl : s.ms = none) (tl : t.ms = none) :
    eventsFor domainCode s = eventsFor domainCode t := by
  simp only [domainCode, eventsFor]
  simp (disch := first | exact sl | exact tl) only [store_effect, load_rip_q, move_imm_q, move_q, bswap_step]
  simp (config := {decide := true}) [storeQ, observes, localAccesses, dataAccesses, operandAccess,
    Ea.addr, Ea.offset, Regs.get_set_ne, Regs.get_set_same, pc, work]

theorem seed_events_public {s t : Cpu} (pc : s.rip = t.rip) (sl : s.ms = none) (tl : t.ms = none) :
    eventsFor seedCode s = eventsFor seedCode t := by
  simp only [seedCode, eventsFor]
  simp (disch := first | exact sl | exact tl) only [lea_q]
  simp [observes, localAccesses, dataAccesses, operandAccess, pc]

theorem events_append (xs ys : List Instr) (s : Cpu) :
    eventsFor (xs ++ ys) s = eventsFor xs s ++ eventsFor ys (run xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, eventsFor, run, List.foldl_cons, ih]

end Crypto.Kzg.CellChallenge.X86_64
