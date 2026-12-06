import Proofs.Ed25519FePow.RISCV64Entry
import Proofs.Ed25519PublicKey.RISCV64CallerPowerOutput

namespace Crypto.Ed25519.FePow.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText PointByteArea PointByteArea.readWord PowerOutputAccess
  callerLeaveData powerWriteWord powerOutputCode powerReturnCode output_prefix forwardEven segmentFromLoadedText)

def outputImage := (instructions.drop 47).take 8
def statusImage := (instructions.drop 55).take 1
def returnImage := instructions.drop 56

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
theorem copy_from_memory {s : CPU} {base : Addr}
    (text : CallerText instructions base 178 s) (pc : s.pc = base + 120#64) (baseEven : base.toNat % 2 = 0)
    (source : PointByteArea s (s.reg 2#5 + 32#64) 32)
    (target : ∀ i : Fin 4, let write := Access.write (s.reg 8#5 + wordOffset i.val) .double
      write.permitted s.mem = true ∧ RAMWindow write.span.1 write.span.2)
    (apart : PowerOutputAccess s) :
    SegmentAccess outputImage powerOutputCode s (execute powerOutputCode s) := by
  have split : instructions.take 47 ++ outputImage ++ instructions.drop 55 =
      instructions := by decide +kernel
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
    · exact target ⟨i, bound⟩
  exact segmentFromLoadedText base (instructions.take 47) outputImage (instructions.drop 55)
    powerOutputCode pc even (by rw [split]; exact text.loaded) 178 text.ram text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (fun a h => (allowed a h).1) (fun a h => (allowed a h).2)

theorem status_from_text {s : CPU} {base : Addr}
    (text : CallerText instructions base 178 s) (pc : s.pc = base + 144#64)
    (baseEven : base.toNat % 2 = 0) :
    SegmentAccess statusImage [successStatus] s (execute [successStatus] s) := by
  have split : instructions.take 55 ++ statusImage ++ instructions.drop 56 = instructions := by decide +kernel
  have even : s.pc.toNat % 2 = 0 := by rw [pc]; exact forwardEven base 144 baseEven (by decide)
  have noData : dataEvents [successStatus] s = [] := rfl
  exact segmentFromLoadedText base (instructions.take 55) statusImage (instructions.drop 56)
    [successStatus] pc even (by rw [split]; exact text.loaded) 178 text.ram text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (fun a h => by rw [noData] at h; exact False.elim (List.not_mem_nil h))
    (fun a h => by rw [noData] at h; exact False.elim (List.not_mem_nil h))

set_option maxRecDepth 8192 in
theorem return_from_memory {s : CPU} {base : Addr}
    (text : CallerText instructions base 178 s) (pc : s.pc = base + 146#64) (baseEven : base.toNat % 2 = 0)
    (frame : PointByteArea s (s.reg 2#5 + 64#64) 104) :
    SegmentAccess returnImage powerReturnCode s (execute powerReturnCode s) := by
  have split : instructions.take 56 ++ returnImage = instructions := List.take_append_drop _ _
  have even : s.pc.toNat % 2 = 0 := by rw [pc]; exact forwardEven base 146 baseEven (by decide)
  have allowed (a : Access) (present : a ∈ dataEvents powerReturnCode s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    unfold powerReturnCode at present
    rw [callerLeaveData] at present
    obtain ⟨slot, used, eq⟩ := List.mem_map.mp present
    have bound := of_decide_eq_true (List.all_eq_true.mp
      (show frameSlots.all (fun r => decide (r.index < 13)) = true by decide +kernel) slot used)
    subst a
    change (Access.read (s.reg 2#5 + savedOffset 64 slot) .double).permitted s.mem = true ∧
      RAMWindow (s.reg 2#5 + savedOffset 64 slot) 8
    rw [savedOffset, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact frame.readWord (8 * slot.index) (by omega) (by omega)
  exact segmentFromLoadedText base (instructions.take 56) returnImage []
    powerReturnCode pc even (by rw [List.append_nil, split]; exact text.loaded) 178 text.ram text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (fun a h => (allowed a h).1) (fun a h => (allowed a h).2)

end Crypto.Ed25519.FePow.RISCV64
