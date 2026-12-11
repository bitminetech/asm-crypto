import Proofs.KzgFrFromU64.ARMReturn
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.Kzg.FrFromU64.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append restore_code_events frameReturnEvents restoreCode)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (writeLimbs)

private def releaseEvents (pc stack link : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, stack, stack, []⟩,
   ⟨pc + 4#64, pc + 8#64, stack, stack + 32#64, []⟩] ++
  frameReturnEvents (pc + 8#64) (stack + 32#64) 96#64 link

private theorem tail_events_at (s : State) (aligned : (released s).spAligned = true)
    (read : ∀ i : Fin 12, (released s).mem.canRead ((released s).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents afterCall s = releaseEvents s.pc s.sp ((released s).mem.read64 ((released s).sp + 8#64)) := by
  have split : afterCall = [zeroStatus] ++ [.addSubImm .W64 .ADD .sp .sp 32 false] ++ restoreCode 96#64 := rfl
  let u := reported s
  have alignedU : (released u).spAligned = true := aligned
  have readU : ∀ i : Fin 12, (released u).mem.canRead ((released u).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := read
  rw [split, decodedEvents_append, decodedEvents_append, Crypto.Poly1305.ARM64.run_append, report_effect, release_effect,
    restore_code_events _ _ alignedU readU]
  have step : instructionObservation (.addSubImm .W64 .ADD .sp .sp 32 false) u =
      ⟨u.pc, u.pc + 4#64, u.sp, u.sp + 32#64, []⟩ := by
    unfold instructionObservation
    have same := release_effect u
    change Arm64.execInstWithSvc Arm64.noSyscalls (.addSubImm .W64 .ADD .sp .sp 32 false) u = _ at same
    rw [same]
    rfl
  have status : instructionObservation zeroStatus s = ⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩ := rfl
  change [instructionObservation zeroStatus s] ++
    [instructionObservation (.addSubImm .W64 .ADD .sp .sp 32 false) u] ++
    frameReturnEvents (released u).pc (released u).sp 96#64
      ((released u).mem.read64 ((released u).sp + 8#64)) = _
  rw [status, step]
  simp only [releaseEvents, List.cons_append, List.nil_append]
  simp only [u, reported, released, Arm64.State.setPC, Arm64.State.writeReg64,
    Arm64.State.writeReg, BitVec.add_assoc]
  rfl

private theorem release_events_congr {pc next sp stack link ret : Word}
    (nextPC : pc = next) (nextSP : sp = stack) (target : link = ret) :
    releaseEvents pc sp link = releaseEvents next stack ret := by
  subst next stack ret
  rfl

private theorem release_address (s : State) {stack returnAddress : Word}
    (sp : (released s).sp = stack) (read : s.mem.read64 (stack + 8#64) = returnAddress) :
    (released s).mem.read64 ((released s).sp + 8#64) = returnAddress :=
  (congrArg (fun p => s.mem.read64 (p + 8#64)) sp).trans read

private theorem suffix_at (s : State) {pc sp returnAddress : Word}
    (start : s.pc = pc) (stack : s.sp = sp)
    (alignment : (released s).spAligned = true)
    (read : ∀ i : Fin 12, (released s).mem.canRead ((released s).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (link : (released s).mem.read64 ((released s).sp + 8#64) = returnAddress) :
    decodedEvents afterCall s = releaseEvents pc sp returnAddress :=
  (tail_events_at s alignment read).trans (release_events_congr start stack link)

attribute [local irreducible] multiplied called released

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem suffix_events {base : Word} {c : Invocation base} (ready : CallReady c)
    (output : Words) (memory : (multiplied c.cpu).mem = writeLimbs (called c.cpu).mem (outputRegion c.cpu).base output)
    (pc : (multiplied c.cpu).pc = base + 60#64) :
    decodedEvents afterCall (multiplied c.cpu) =
    releaseEvents (base + 60#64) (locals c.cpu) (c.cpu.readReg64 .lr) := by
  have stack := released_stack ready
  exact suffix_at (multiplied c.cpu) pc (multiplied_stack ready)
    (release_aligned (multiplied c.cpu) stack c.savedAligned)
    (fun i => release_readable (multiplied c.cpu) stack _ (frame_readable ready output memory i))
    (release_address (multiplied c.cpu) stack (frame_saved ready output memory 1))

end Crypto.Kzg.FrFromU64.ARM64
