import Proofs.Ed25519PublicKey.RISCV64CallerPowerEntry

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)

private theorem powerWrite_data (s : CPU) (i : Nat) :
    dataEvents (powerWriteWord i) s =
      [.read (s.reg 2#5 + 32#64 + wordOffset i) .double,
        .write (s.reg 8#5 + wordOffset i) .double] := by
  simp (config := {decide := true}) [powerWriteWord, dataEvents, Crypto.Poly1305.RISCV64.scalar,
    Op.accesses, Op.step, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    wordOffset, BitVec.ofNat_add, BitVec.add_assoc]

private theorem powerOutput_data (s : CPU) (apart : PowerOutputAccess s) (n : Nat) (bound : n ≤ 4) :
    dataEvents ((List.range n).flatMap powerWriteWord) s = (List.range n).flatMap (fun i =>
      [.read (s.reg 2#5 + 32#64 + wordOffset i) .double, .write (s.reg 8#5 + wordOffset i) .double]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have previous := (output_prefix s apart n (by omega)).2
    rw [List.range_succ, List.flatMap_append, dataEvents_append, ih (by omega),
      List.flatMap_singleton, powerWrite_data]
    rw [show (execute ((List.range n).flatMap powerWriteWord) s).reg 2#5 = _ from previous 2#5 (by decide),
      show (execute ((List.range n).flatMap powerWriteWord) s).reg 8#5 = _ from previous 8#5 (by decide)]
    simp only [List.flatMap_append, List.flatMap_singleton]

set_option maxRecDepth 8192 in
theorem powerOutput_fromMemory {s : CPU} {base : Addr}
    (text : CallerText powerInstructions base 178 s) (pc : s.pc = base + 120#64) (baseEven : base.toNat % 2 = 0)
    (source : PointByteArea s (s.reg 2#5 + 32#64) 32) (target : PointByteArea s (s.reg 8#5) 32)
    (apart : PowerOutputAccess s) :
    SegmentAccess powerOutputImage powerOutputCode s (execute powerOutputCode s) := by
  have split : powerInstructions.take 47 ++ powerOutputImage ++ powerInstructions.drop 55 =
      powerInstructions := by decide +kernel
  have even : s.pc.toNat % 2 = 0 := by rw [pc]; exact forwardEven base 120 baseEven (by decide)
  have allowed (a : Access) (present : a ∈ dataEvents powerOutputCode s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    unfold powerOutputCode at present
    rw [powerOutput_data s apart 4 (by decide)] at present
    obtain ⟨i, fit, seen⟩ := List.mem_flatMap.mp present
    have bound := List.mem_range.mp fit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl
    · exact source.readWord (8 * i) (by omega) (by omega)
    · exact target.writeWord (8 * i) (by omega) (by omega)
  exact segmentFromLoadedText base (powerInstructions.take 47) powerOutputImage (powerInstructions.drop 55)
    powerOutputCode pc even (by rw [split]; exact text.loaded) 178 text.ram text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (fun a h => (allowed a h).1) (fun a h => (allowed a h).2)

set_option maxRecDepth 8192 in
theorem powerReturn_fromMemory {s : CPU} {base : Addr}
    (text : CallerText powerInstructions base 178 s) (pc : s.pc = base + 144#64) (baseEven : base.toNat % 2 = 0)
    (frame : PointByteArea s (s.reg 2#5 + 64#64) 104) :
    SegmentAccess powerReturnImage powerReturnWithStatus s (execute powerReturnWithStatus s) := by
  have split : powerInstructions.take 55 ++ powerReturnImage = powerInstructions := List.take_append_drop _ _
  have even : s.pc.toNat % 2 = 0 := by rw [pc]; exact forwardEven base 144 baseEven (by decide)
  have allowed (a : Access) (present : a ∈ dataEvents powerReturnWithStatus s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    have statusFrame (u : CPU) : (Op.step powerStatus u).reg 2#5 = u.reg 2#5 := by
      simp (config := {decide := true}) [powerStatus, Crypto.Poly1305.RISCV64.scalar,
        Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
        Crypto.RISCV64.Instruction.step, CPU.reg, CPU.put, CPU.advance]
    change a ∈ dataEvents (powerStatus :: callerLeave 64) s at present
    change a ∈ dataEvents (callerLeave 64) (Op.step powerStatus s) at present
    rw [callerLeaveData, statusFrame] at present
    obtain ⟨slot, used, eq⟩ := List.mem_map.mp present
    have bound := of_decide_eq_true (List.all_eq_true.mp
      (show frameSlots.all (fun r => decide (r.index < 13)) = true by decide +kernel) slot used)
    subst a
    change (Access.read (s.reg 2#5 + savedOffset 64 slot) .double).permitted s.mem = true ∧
      RAMWindow (s.reg 2#5 + savedOffset 64 slot) 8
    rw [savedOffset, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact frame.readWord (8 * slot.index) (by omega) (by omega)
  exact segmentFromLoadedText base (powerInstructions.take 55) powerReturnImage []
    powerReturnWithStatus pc even (by rw [List.append_nil, split]; exact text.loaded) 178 text.ram text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (fun a h => (allowed a h).1) (fun a h => (allowed a h).2)

end Crypto.Ed25519.PublicKey.RISCV64
