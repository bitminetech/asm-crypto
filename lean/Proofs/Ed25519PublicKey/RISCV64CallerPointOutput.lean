import Proofs.Ed25519PublicKey.RISCV64ReboundPointLoopMemory
import Proofs.Ed25519PublicKey.RISCV64PointCoreFrameAdmission

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width InRegion Reg)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.ARM64.Imported (caller_read_of_bytes caller_write_of_bytes)

private theorem outputPair_data (s : CPU) (i : Nat) :
    dataEvents (pointOutputPair i) s =
      [.read (s.reg 2#5 + wordOffset i) .double, .write (s.reg 8#5 + wordOffset i) .double] := by
  simp (config := {decide := true}) [pointOutputPair, dataEvents, Crypto.SHA512Block.RISCV64.scalar,
    Op.accesses, Op.step, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]

private theorem pointOutput_data (s : CPU) (apart : PointOutputDisjoint s) (n : Nat) (fit : n ≤ 16) :
    dataEvents (pointOutputCode n) s = (List.range n).flatMap (fun i =>
      [.read (s.reg 2#5 + wordOffset i) .double, .write (s.reg 8#5 + wordOffset i) .double]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have view := pointOutput_effect s apart n (by omega)
    rw [pointOutputCode, dataEvents_append, ih (by omega), outputPair_data, view.reg 2#5 (by decide),
      view.reg 8#5 (by decide), List.range_succ, List.flatMap_append]
    rfl

private theorem pointOutput_grants {s : CPU}
    (source : PointByteArea s (s.reg 2#5) 128) (target : PointByteArea s (s.reg 8#5) 128)
    (apart : PointOutputDisjoint s) (a : Access) (within : a ∈ dataEvents (pointOutputCode 16) s) :
    a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  rw [pointOutput_data s apart 16 (by decide)] at within
  obtain ⟨i, inside, access⟩ := List.mem_flatMap.mp within
  have bound := List.mem_range.mp inside
  have addr (base : Addr) : InRegion base 128 (base + wordOffset i) .double :=
    ⟨8 * i, by change 8 * i + 8 ≤ 128; omega, by change 8 * i % 8 = 0; omega, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at access
  rcases access with rfl | rfl
  · exact ⟨(addr _).permitted_read source.aligned (caller_read_of_bytes _ _ _ source.read),
      source.ram.offset (k := 8 * i) (size := 8) (by omega) (by decide)⟩
  · exact ⟨(addr _).permitted_write target.aligned (caller_write_of_bytes _ _ _ target.write),
      target.ram.offset (k := 8 * i) (size := 8) (by omega) (by decide)⟩

set_option maxRecDepth 8192 in
theorem pointOutput_fromMemory {s : CPU} {base : Addr}
    (text : CallerText pointMulInstructions base 386 s) (pc : s.pc = base + 258#64) (even : base.toNat % 2 = 0)
    (source : PointByteArea s (s.reg 2#5) 128) (target : PointByteArea s (s.reg 8#5) 128)
    (apart : PointOutputDisjoint s) :
    SegmentAccess pointOutputImage (pointOutputCode 16) s (execute (pointOutputCode 16) s) := by
  have split : pointMulInstructions.take 95 ++ pointOutputImage ++ pointMulInstructions.drop 127 =
      pointMulInstructions := by decide +kernel
  have aligned : s.pc.toNat % 2 = 0 := by rw [pc]; exact forwardEven base 258 even (by decide)
  exact segmentFromLoadedText base (pointMulInstructions.take 95) pointOutputImage (pointMulInstructions.drop 127)
    (pointOutputCode 16) pc aligned (by rw [split]; exact text.loaded) 386 text.ram text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (fun a h => (pointOutput_grants source target apart a h).1)
    (fun a h => (pointOutput_grants source target apart a h).2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem pointMulReturn_fromMemory {s : CPU} {base : Addr}
    (text : CallerText pointMulInstructions base 386 s) (pc : s.pc = base + 354#64) (even : base.toNat % 2 = 0)
    (frame : PointByteArea s (s.reg 2#5 + 384#64) 104) :
    SegmentAccess pointMulReturnImage pointMulReturnCode s (execute pointMulReturnCode s) := by
  have split : pointMulInstructions.take 127 ++ pointMulReturnImage = pointMulInstructions := List.take_append_drop _ _
  have aligned : s.pc.toNat % 2 = 0 := by rw [pc]; exact forwardEven base 354 even (by decide)
  have grant (a : Access) (member : a ∈ dataEvents pointMulReturnCode s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    change a ∈ dataEvents PointOperation.doubling.returnCode s at member
    rw [pointCoreReturnEvents] at member
    obtain ⟨slot, used, eq⟩ := List.mem_map.mp member
    have small := of_decide_eq_true (List.all_eq_true.mp
      (show frameSlots.all (fun r => decide (r.index < 13)) = true by decide +kernel) slot used)
    subst a
    change (Access.read (s.reg 2#5 + savedOffset 384 slot) .double).permitted s.mem = true ∧
      RAMWindow (s.reg 2#5 + savedOffset 384 slot) 8
    rw [savedOffset, BitVec.ofNat_add, ← BitVec.add_assoc]
    have address : InRegion (s.reg 2#5 + 384#64) 104
        (s.reg 2#5 + 384#64 + wordOffset slot.index) .double :=
      ⟨8 * slot.index, by change 8 * slot.index + 8 ≤ 104; omega, by change 8 * slot.index % 8 = 0; omega, rfl⟩
    have fit : 8 * slot.index + 8 ≤ 104 := by omega
    refine ⟨address.permitted_read frame.aligned (caller_read_of_bytes _ _ _ frame.read), ?_⟩
    change RAMWindow (s.reg 2#5 + 384#64 + wordOffset slot.index) 8
    exact frame.ram.offset (k := 8 * slot.index) (size := 8) fit (by decide)
  exact segmentFromLoadedText base (pointMulInstructions.take 127) pointMulReturnImage []
    pointMulReturnCode pc aligned (by rw [List.append_nil, split]; exact text.loaded) 386 text.ram text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (fun a h => (grant a h).1) (fun a h => (grant a h).2)

end Crypto.Ed25519.PublicKey.RISCV64
