import Proofs.AES128GCMAD.ARMFirstMaterial
import Proofs.AES128GCMAE.ARMWorkRegisters

namespace Crypto.AES128GCMAD.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation ModeledCPUABI runDecoded)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.HMACSHA256.ARM64 (savedRegister frameMem)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame expandBudget encrypt4Budget)
open Crypto.AES128GCMAE.ARM64 (Addr workspaceBase callStack workingStack entryCapacity wrapperRegisters zeroBlocks nonceBlocks dataCounter
  prepareEncryption initialWrites)

structure WorkArguments {base : Addr} (call : Invocation base) (s : State) : Prop where
  key : s.readReg64 .x19 = call.cpu.readReg64 .x0
  iv : s.readReg64 .x20 = call.cpu.readReg64 .x1
  sealed : s.readReg64 .x21 = call.cpu.readReg64 .x2
  aad : s.readReg64 .x22 = call.cpu.readReg64 .x3
  output : s.readReg64 .x23 = call.cpu.readReg64 .x4
  count : (s.readReg64 .x24).toNat = call.sealed.bytes.size - 16

theorem WorkArguments.frame {base : Addr} {call : Invocation base} {s t : State} (old : WorkArguments call s)
    (keep : RegisterFrame wrapperRegisters s t) : WorkArguments call t :=
  ⟨(keep.regs 19#5 (by decide)).trans old.key, (keep.regs 20#5 (by decide)).trans old.iv,
    (keep.regs 21#5 (by decide)).trans old.sealed, (keep.regs 22#5 (by decide)).trans old.aad,
    (keep.regs 23#5 (by decide)).trans old.output, (congrArg BitVec.toNat (keep.regs 24#5 (by decide))).trans old.count⟩

theorem WorkArguments.saved {base : Addr} {call : Invocation base} {s t : State} (old : WorkArguments call s)
    (keep : ∀ i : Fin 12, i.val ≠ 1 → t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) :
    WorkArguments call t :=
  ⟨(keep 2 (by decide)).trans old.key, (keep 3 (by decide)).trans old.iv,
    (keep 4 (by decide)).trans old.sealed, (keep 5 (by decide)).trans old.aad,
    (keep 6 (by decide)).trans old.output, (congrArg BitVec.toNat (keep 7 (by decide))).trans old.count⟩

theorem WorkArguments.abi {base : Addr} {call : Invocation base} {s t : State} (old : WorkArguments call s)
    (keep : ModeledCPUABI s t) : WorkArguments call t :=
  ⟨(keep.x18_to_x30 19 (by decide)).trans old.key, (keep.x18_to_x30 20 (by decide)).trans old.iv,
    (keep.x18_to_x30 21 (by decide)).trans old.sealed, (keep.x18_to_x30 22 (by decide)).trans old.aad,
    (keep.x18_to_x30 23 (by decide)).trans old.output, (congrArg BitVec.toNat (keep.x18_to_x30 24 (by decide))).trans old.count⟩

structure OpeningPrefix {base : Addr} (call : Invocation base) (s : State) : Prop where
  pc : s.pc = base + 0xb8#64
  stack : s.sp = workspaceBase call.cpu
  running : s.status = .Running
  arguments : WorkArguments call s
  materials : FirstMaterial call s
  localFrame : ∀ p, ¬(workingStack call.cpu).Contains p → s.mem.cells p = (frameMem call.cpu 96#64).cells p

theorem OpeningPrefix.frame {base : Addr} {call : Invocation base} {s : State} (initial : OpeningPrefix call s)
    (p : Addr) (outside : ¬(callStack call.cpu).Contains p) : s.mem.cells p = call.cpu.mem.cells p :=
  (initial.localFrame p (fun hit => outside (working_inside_stack call p hit))).trans
    (frame_keeps_outside_stack call p outside)

structure OpeningSetupTrace {base : Addr} (call : Invocation base) (events : List InstructionObservation) : Prop where
  phases : ∃ guarded initialized expand blocks,
    ExpansionTrace call guarded expand ∧ BlockCipherTrace call initialized blocks ∧
    expand.length ≤ 3 + expandBudget ∧ blocks.length ≤ 1 + encrypt4Budget ∧
    events = (((entryVisit call ++ expand) ++ initialBlockEvents base (workspaceBase call.cpu) (call.cpu.readReg64 .x1)) ++ blocks)

theorem OpeningSetupTrace.bounded {base : Addr} {call : Invocation base} {events : List InstructionObservation}
    (trace : OpeningSetupTrace call events) : events.length ≤ 46 + expandBudget + encrypt4Budget := by
  obtain ⟨_, _, _, _, _, _, expand, cipher, observed⟩ := trace.phases
  have guard := entry_visit_bounded call
  have init : (initialBlockEvents base (workspaceBase call.cpu) (call.cpu.readReg64 .x1)).length = 19 := rfl
  rw [observed, List.length_append, List.length_append, List.length_append, init]
  omega

set_option maxRecDepth 11000 in
set_option maxHeartbeats 4000000 in
theorem opening_prefix {base : Addr} (call : Invocation base) (hasTag : 16 ≤ call.sealed.bytes.size)
    (room : 24 + (call.sealed.bytes.size - 16) ≤ (entryCapacity call.cpu).toNat) :
    ∃ obs out, LinkedExecution (imageAt base) call.cpu obs out ∧ OpeningPrefix call out ∧ OpeningSetupTrace call obs := by
  let entry := prologueAndGuards call.cpu
  obtain ⟨first, guard, ready, guardTrace⟩ := ready_caller call hasTag room
  have arguments : WorkArguments call entry := ⟨ready.key, ready.iv, ready.sealed, ready.aad, ready.output, ready.count⟩
  obtain ⟨expandObs, expanded, expansion, schedule, expandBound, expandTrace⟩ := expand_schedule call guard ready
  have expandedArgs := arguments.saved schedule.saved
  let zero := runDecoded zeroBlocks expanded
  let nonce := runDecoded nonceBlocks zero
  let counter := runDecoded dataCounter nonce
  let blocks := runDecoded prepareEncryption counter
  obtain ⟨initObs, initialization, init, _, initTrace⟩ := initialize_blocks call (guard.append expansion) ready schedule
  have zeroArgs := expandedArgs.frame (decoded_register_frame _ zeroBlocks expanded (by decide +kernel))
  have nonceArgs := zeroArgs.frame (decoded_register_frame _ nonceBlocks zero (by decide +kernel))
  have counterArgs := nonceArgs.frame (decoded_register_frame _ dataCounter nonce (by decide +kernel))
  have blockArgs : WorkArguments call blocks := counterArgs.frame (decoded_register_frame _ prepareEncryption counter (by decide +kernel))
  obtain ⟨cipherObs, out, cipher, encrypted, cipherBound, cipherTrace⟩ := encrypt_first_blocks call ((guard.append expansion).append initialization) schedule init
  refine ⟨((first ++ expandObs) ++ initObs) ++ cipherObs, out, ((guard.append expansion).append initialization).append cipher,
    ⟨encrypted.pc, encrypted.stack, encrypted.running, blockArgs.saved encrypted.saved,
      first_cipher_material call ready schedule init encrypted, ?_⟩, ?_⟩
  · intro p outside
    have child (depth : Nat) (fits : depth ≤ 624) (hit : (stackRegion (workspaceBase call.cpu) depth).Contains p) : False :=
      outside (working_child_inside call depth fits p hit)
    have work (off len : Nat) (fits : off + len ≤ 816) (hit : (⟨workspaceBase call.cpu + BitVec.ofNat 64 off, len⟩ : Region).Contains p) : False :=
      outside (working_slot_inside call off len fits p hit)
    have offSchedule : ¬(⟨workspaceBase call.cpu, 704⟩ : Region).Contains p := fun hit =>
      work 0 704 (by decide) (by simpa only [BitVec.add_zero] using hit)
    exact (encrypted.frame p (child 384 (by decide)) (work 704 64 (by decide))).trans
      ((first_blocks_frame call schedule init p (work 704 112 (by decide))).trans
        ((schedule.frame p (child 624 (by decide)) offSchedule).trans
          (congrArg (fun m : Arm64.Memory => m.cells p) ready.memory)))
  · exact ⟨entry, blocks, expandObs, cipherObs, expandTrace, cipherTrace, expandBound, cipherBound,
      by rw [guardTrace, initTrace]⟩

end Crypto.AES128GCMAD.ARM64
