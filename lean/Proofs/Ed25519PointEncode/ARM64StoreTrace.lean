import Proofs.Ed25519PointEncode.ARM64Store
import Proofs.Poly1305.ARM64AeadTraceFragments

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (Replay stepEvents nextEvent traceReads traceWrites checkStraightLine_permitted)
open Crypto.BlsFp2SignBit.ARM64.StandardCall (stationary)

def storeAccesses (s : State) : List (List DataAccess) :=
  [traceReads s.sp [0], traceReads s.sp [32, 40], traceReads s.sp [48, 56], [],
    traceWrites (s.readReg64 .x19) [0, 8], traceWrites (s.readReg64 .x19) [16, 24]]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem storeTraceShape (s : State) (grant : EncodeFinishAccess s) :
    decodedEvents storeResult s = stepEvents s.pc s.sp (storeAccesses s) := by
  have aligned := grant.aligned
  unfold Arm64.State.spAligned at aligned
  have y0 := grant.y ⟨0, by decide⟩
  have y1 := grant.y ⟨1, by decide⟩
  have y2 := grant.y ⟨2, by decide⟩
  have y3 := grant.y ⟨3, by decide⟩
  have w0 := grant.output ⟨0, by decide⟩
  have w1 := grant.output ⟨1, by decide⟩
  have w2 := grant.output ⟨2, by decide⟩
  have w3 := grant.output ⟨3, by decide⟩
  simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.RegFile.read, BitVec.add_assoc] at y0 y1 y2 y3 w0 w1 w2 w3
  simp (config := {decide := true}) [storeResult, storeAccesses, decodedEvents, instructionObservation,
    dataAccesses, stepEvents, nextEvent, traceReads, traceWrites,
    Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execLdp, Arm64.execStp,
    Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.evalAddrMode,
    Arm64.State.spAligned, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Memory.readSized, Arm64.Memory.writeSized, aligned, grant.sign, y0, y1, y2, y3, w0, w1, w2, w3,
    BitVec.add_assoc, pairSize, pairStep, addWithCarry64_add, Arm64.MemWidth.bytes]

private theorem stepEventCovers (pc sp : Word) (access : List (List DataAccess)) {ev : InstructionObservation}
    (found : ev ∈ stepEvents pc sp access) :
    ∃ offset : Nat, offset + 4 ≤ 4 * access.length ∧ ev.pc = pc + BitVec.ofNat 64 offset ∧
      ev.accesses ∈ access := by
  induction access generalizing pc with
  | nil => exact False.elim (List.not_mem_nil found)
  | cons here next ih =>
    rcases List.mem_cons.mp found with rfl | there
    · exact ⟨0, by simp, by simp [nextEvent], List.mem_cons_self⟩
    · obtain ⟨off, bound, address, others⟩ := ih (pc + 4#64) there
      refine ⟨4 + off, by simp only [List.length_cons]; omega, ?_, List.mem_cons_of_mem _ others⟩
      rw [address, BitVec.add_assoc, BitVec.ofNat_add]

private theorem storeAccessBounding (s : State) (e : List DataAccess) (found : e ∈ storeAccesses s)
    (a : DataAccess) (used : a ∈ e) :
    (a.write = false ∧ ∃ off : Nat, off + a.bytes ≤ 64 ∧ a.address = s.sp + BitVec.ofNat 64 off) ∨
    (a.write = true ∧ ∃ off : Nat, off + a.bytes ≤ 32 ∧ a.address = s.readReg64 .x19 + BitVec.ofNat 64 off) := by
  simp only [storeAccesses, traceReads, traceWrites, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false] at found
  rcases found with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at used
  all_goals
    first
    | contradiction
    | (rcases used with rfl | rfl)
    | subst a
  all_goals
    first
    | exact .inl ⟨rfl, 0, (by decide : 0 + 8 ≤ 64), rfl⟩
    | exact .inl ⟨rfl, 32, (by decide : 32 + 8 ≤ 64), rfl⟩
    | exact .inl ⟨rfl, 40, (by decide : 40 + 8 ≤ 64), rfl⟩
    | exact .inl ⟨rfl, 48, (by decide : 48 + 8 ≤ 64), rfl⟩
    | exact .inl ⟨rfl, 56, (by decide : 56 + 8 ≤ 64), rfl⟩
    | exact .inr ⟨rfl, 0, (by decide : 0 + 8 ≤ 32), rfl⟩
    | exact .inr ⟨rfl, 8, (by decide : 8 + 8 ≤ 32), rfl⟩
    | exact .inr ⟨rfl, 16, (by decide : 16 + 8 ≤ 32), rfl⟩
    | exact .inr ⟨rfl, 24, (by decide : 24 + 8 ≤ 32), rfl⟩

theorem storeOwns {base : Word} {c : Invocation base} {s : State} (tail : EncoderTail c s 112)
    {seen : List InstructionObservation} (path : Replay (image base) s storeResult seen (encodedPointStored s)) :
    ∀ ev ∈ seen, CallAccess (borrow base c.cpu) (observedAccessEvent ev) := by
  rw [path.decoded_events, storeTraceShape s (storeGrants tail)]
  intro ev found
  obtain ⟨off, size, pc, reads⟩ := stepEventCovers _ _ _ found
  have length : (storeAccesses s).length = 6 := rfl
  have cpuSP : s.sp = (stackRegion c.cpu).base + BitVec.ofNat 64 256 := by
    rw [tail.stack]
    change c.cpu.sp - 192#64 = c.cpu.sp - 448#64 + 256#64
    bv_omega
  refine ⟨?_, ?_, fun _ h => h.elim, fun _ h => h.elim⟩
  · rintro p (⟨i, small, rfl⟩ | ⟨a, used, read, i, small, rfl⟩)
    · rw [pc, tail.pc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact .inl (.inl (caller_region_contains_offset _ c.encoderFits _
        (by change 112 + (off + i) < 168; omega)))
    · rcases storeAccessBounding s ev.accesses reads a used with ⟨_, k, bound, addr⟩ | ⟨write, _, _, _⟩
      · rw [addr, cpuSP, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        exact .inr (.inl (caller_region_contains_offset _ c.stackValid _
          (by change 256 + (k + i) < 448; omega)))
      · simp [write] at read
  · rintro p ⟨a, used, write, i, small, rfl⟩
    rcases storeAccessBounding s ev.accesses reads a used with ⟨read, _, _, _⟩ | ⟨_, k, bound, addr⟩
    · simp [read] at write
    · rw [addr, tail.destination, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact .inr (caller_region_contains_offset _ c.outputFits _ (by change k + i < 32; omega))

theorem storeRoutine {base : Word} {c : Invocation base} {s : State} (tail : EncoderTail c s 112)
    (tick : Nat) :
    ∃ seen, NativePath base (stationary (borrow base c.cpu)) tick s seen (encodedPointStored s) ∧
      seen.length = 6 ∧ seen = decodedEvents storeResult s ∧ ∀ ev ∈ seen, CallAccess (borrow base c.cpu) (observedAccessEvent ev) := by
  obtain ⟨seen, path, bound⟩ := storeReplay tail
  have straight := checkStraightLine_permitted decodes.2.2.2.2.2.2.2.2.2.2.2.1
  have native := Crypto.ARM64.Linked.replay_linked (imageAt := fun _ : Unit => image base) (routine := ()) path straight
  exact ⟨seen, NativePath.fromSerial (fun _ => Executable.wrapper) native (storeOwns tail path) tick, bound, path.decoded_events, storeOwns tail path⟩

end Crypto.Ed25519.PointEncode.ARM64
