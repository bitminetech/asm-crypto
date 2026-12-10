import Proofs.BlsG1Uncompress.ARMStoreOne

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State Instr)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses caller_region_write
  caller_outside_delta runDecoded addWithCarry64_add)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords writeWords_canWrite writeWords_word writeWords_outside)
open Crypto.Poly1305.ARM64 (addImm)

def outputCoordinate (origin : State) (offset : Nat) : Region := regionSlice (output origin) offset 48

private def zeroPair : Instr := .stp .W64 .xzr .xzr (.PostIndex .x12 16)
private def zeroCode : List Instr := addImm .x12 .x20 96 :: List.replicate 3 zeroPair

private theorem zero_shape : slice 0xc0 0xd0 = zeroCode := by decide +kernel
private theorem zero_checked : Checked 0xc0 zeroCode := by decide +kernel

private def keepPointers (i : Nat) : Bool := i == 19 || i == 20 || i == 21

private theorem zero_registers :
    zeroCode.all (Crypto.AES128CTR.ARM64.preservesRegisters keepPointers) = true := by decide +kernel

private def zeroDest (s : State) : Address := s.readReg64 .x20 + 96#64

def zeroCoordinateEvents (pc sp dest : Address) : List InstructionObservation :=
  let writes (offset : Address) (p : Address) : InstructionObservation :=
    ⟨pc + offset, pc + (offset + 4#64), sp, sp, [⟨true, p, 8⟩, ⟨true, p + 8#64, 8⟩]⟩
  [⟨pc, pc + 4#64, sp, sp, []⟩, writes 4 dest, writes 8 (dest + 16#64), writes 12 (dest + 32#64)]

private structure ZeroFacts (s out : State) : Prop where
  memory : out.mem = writeWords s.mem (zeroDest s) (fun _ => 0) 6
  pc : out.pc = s.pc + 16#64
  stack : out.sp = s.sp
  live : out.status = s.status
  observations : decodedEvents zeroCode s = zeroCoordinateEvents s.pc s.sp (zeroDest s)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 4500000 in
private theorem zero_facts (s : State)
    (g0 : s.mem.canWrite (zeroDest s) 8 = true)
    (g1 : s.mem.canWrite (zeroDest s + 8#64) 8 = true)
    (g2 : s.mem.canWrite (zeroDest s + 16#64) 8 = true)
    (g3 : s.mem.canWrite (zeroDest s + 24#64) 8 = true)
    (g4 : s.mem.canWrite (zeroDest s + 32#64) 8 = true)
    (g5 : s.mem.canWrite (zeroDest s + 40#64) 8 = true) : ZeroFacts s (runDecoded zeroCode s) := by
  simp (config := {decide := true}) [zeroDest, State.readReg64, Arm64.RegFile.read, BitVec.add_assoc] at g0 g1 g2 g3 g4 g5
  constructor <;>
    simp (config := {decide := true}) [zeroCode, zeroPair, addImm, runDecoded, writeWords, zeroDest,
      decodedEvents, zeroCoordinateEvents, instructionObservation, dataAccesses,
      Arm64.execInstWithSvc, Arm64.execStp, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.evalAddrMode,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
      Arm64.Memory.writeSized, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
      State.setMem, State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add,
      Crypto.ARM64.Imported.canWrite_write64, BitVec.add_assoc, g0, g1, g2, g3, g4, g5]

private theorem zero_bytes (m : Arm64.Memory) (position : Address) :
    (readWords (writeWords m position (fun _ => 0) 6) position).bytes = EthLib.Base.ByteOrder.toLE 48 0 := by
  let cleared := writeWords m position (fun _ => 0) 6
  have zero (i : Nat) (fits : i < 6) :
      cleared.read64 (position + BitVec.ofNat 64 (8 * i)) = 0 :=
    writeWords_word m position (fun _ => 0) 6 i fits (by decide)
  have h0 : cleared.read64 position = 0 := by simpa using zero 0 (by decide)
  have h1 : cleared.read64 (position + 8#64) = 0 := zero 1 (by decide)
  have h2 : cleared.read64 (position + 16#64) = 0 := zero 2 (by decide)
  have h3 : cleared.read64 (position + 24#64) = 0 := zero 3 (by decide)
  have h4 : cleared.read64 (position + 32#64) = 0 := zero 4 (by decide)
  have h5 : cleared.read64 (position + 40#64) = 0 := zero 5 (by decide)
  change (readWords cleared position).bytes = _
  change (BlsFpNeg.Words.mk (cleared.read64 position)
    (cleared.read64 (position + 8#64))
    (cleared.read64 (position + 16#64))
    (cleared.read64 (position + 24#64))
    (cleared.read64 (position + 32#64))
    (cleared.read64 (position + 40#64))).bytes = _
  rw [h0, h1, h2, h3, h4, h5]
  decide +kernel

attribute [local irreducible] runDecoded

structure InfinityZeroed (base : Address) (origin before out : State) : Prop where
  cursor : Cursor base origin out 0xd0
  zero : (readWords out.mem ((output origin).base + 96#64)).bytes = EthLib.Base.ByteOrder.toLE 48 0
  frame : ∀ p, ¬(outputCoordinate origin 96).Contains p → out.mem.cells p = before.mem.cells p

set_option maxRecDepth 17000 in
set_option maxHeartbeats 4500000 in
theorem zero_infinity_traced {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s 0xc0) (ctx : Context base c.cpu s) :
    ∃ out, LinkedExecution (imageAt base) s
        (zeroCoordinateEvents s.pc s.sp (outputCoordinate c.cpu 96).base) out ∧
      InfinityZeroed base c.cpu s out := by
  have valid : (outputCoordinate c.cpu 96).Valid :=
    regionSlice_valid _ 96 48 c.outputValid (by change 96 + 48 ≤ 144; decide)
  have inside (p : Address) (hit : (outputCoordinate c.cpu 96).Contains p) :
      (output c.cpu).Contains p :=
    regionSlice_inside _ 96 48 c.outputValid (by change 96 + 48 ≤ 144; decide) p hit
  have pointer : zeroDest s = (outputCoordinate c.cpu 96).base := by
    rw [zeroDest, cur.outputPointer]
    rfl
  have write (i : Fin 6) : s.mem.canWrite (zeroDest s + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [pointer]
    exact caller_region_write _ _ valid (fun p h => ctx.write p (c.writeOutput p (inside p h))) _ _
      (by change 8 * i.val + 8 ≤ 48; have bound := i.isLt; omega)
  have first : s.mem.canWrite (zeroDest s) 8 = true := by simpa using write 0
  have result := zero_facts s first (write 1) (write 2) (write 3) (write 4) (write 5)
  obtain ⟨events, replay, run⟩ := wrapper_segment zero_checked cur.pc (ctx.loaded .wrapper) (result.live.trans cur.live)
  have seen := (Crypto.BlsG2Neg.ARM64.replay_observes replay).trans result.observations
  rw [pointer] at seen
  rw [seen] at run
  have kept := decoded_register_frame keepPointers zeroCode s zero_registers
  refine ⟨runDecoded zeroCode s, run, ⟨⟨?_, result.stack.trans cur.stack, (kept.regs 19 (by decide)).trans cur.inputPointer,
    (kept.regs 20 (by decide)).trans cur.outputPointer, (kept.regs 21 (by decide)).trans cur.header,
    result.live.trans cur.live⟩, ?_, ?_⟩⟩
  · rw [result.pc, cur.pc, BitVec.add_assoc]
    rfl
  · change (readWords _ (outputCoordinate c.cpu 96).base).bytes = _
    rw [result.memory, ← pointer]
    exact zero_bytes s.mem (zeroDest s)
  · intro p outside
    rw [result.memory]
    apply writeWords_outside
    have held := caller_outside_delta (outputCoordinate c.cpu 96) valid p outside
    rw [pointer]
    exact held

theorem zero_infinity {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s 0xc0) (ctx : Context base c.cpu s) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧ InfinityZeroed base c.cpu s out := by
  obtain ⟨out, path, result⟩ := zero_infinity_traced c cur ctx
  exact ⟨out, _, path, result⟩

end Crypto.BlsG1Uncompress.ARM64
