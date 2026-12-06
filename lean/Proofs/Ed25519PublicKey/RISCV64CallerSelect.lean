import Proofs.Ed25519PublicKey.RISCV64CallerMask
import Proofs.Ed25519PublicKey.RISCV64PointFieldMemory

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.ARM64.Imported (caller_read_of_bytes caller_write_of_bytes)

private theorem selectWord_data (s : CPU) :
    dataEvents pointSelectWord s =
      [.read (s.reg 7#5) .double, .read (s.reg 7#5 + 128#64) .double, .write (s.reg 7#5) .double] := by
  simp (config := {decide := true}) [pointSelectWord, dataEvents,
    Crypto.SHA512Block.RISCV64.scalar, Op.accesses, Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put,
    Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_write]

private theorem selectWord_fromText {base : Addr} {s : CPU}
    (text : CallerText pointMulInstructions base 386 s)
    (pc : s.pc = base + 222#64) (even : base.toNat % 2 = 0)
    (accumulator : PointByteArea s (s.reg 7#5) 8)
    (candidate : PointByteArea s (s.reg 7#5 + 128#64) 8) :
    SegmentAccess pointSelectImage pointSelectWord s (execute pointSelectWord s) := by
  have startEven : s.pc.toNat % 2 = 0 := by
    rw [pc]
    exact forwardEven base 222 even (by decide)
  have grant (a : Access) (h : a ∈ dataEvents pointSelectWord s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [selectWord_data] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨by simp [Access.permitted, Width.bytes, accumulator.aligned,
        caller_read_of_bytes _ _ _ accumulator.read], accumulator.ram⟩
    · refine ⟨?_, candidate.ram⟩
      change (((s.reg 7#5 + 128#64).toNat % 8 == 0) && s.mem.canRead (s.reg 7#5 + 128#64) 8) = true
      rw [candidate.aligned, caller_read_of_bytes _ _ _ candidate.read]
      rfl
    · exact ⟨by simp [Access.permitted, Width.bytes, accumulator.aligned,
        caller_write_of_bytes _ _ _ accumulator.write], accumulator.ram⟩
  have split : pointMulInstructions.take 85 ++ pointSelectImage ++ pointMulInstructions.drop 93 =
      pointMulInstructions := by decide +kernel
  exact segmentFromLoadedText base (pointMulInstructions.take 85) pointSelectImage (pointMulInstructions.drop 93)
    pointSelectWord pc startEven (by rw [split]; exact text.loaded) 386 text.ram text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (fun a h => (grant a h).1) (fun a h => (grant a h).2)

private structure SelectPrefix (s t : CPU) (base : Addr) : Prop where
  text : CallerText pointMulInstructions base 386 t
  area : PointByteArea t (s.reg 7#5) 256

set_option maxRecDepth 8192 in
theorem pointSelect_fromText {s : CPU} {base : Addr}
    (text : CallerText pointMulInstructions base 386 s)
    (pc : s.pc = base + 222#64) (even : base.toNat % 2 = 0)
    (area : PointByteArea s (s.reg 7#5) 256) (bit : Bool)
    (mask : s.reg 6#5 = if bit then -1#64 else 0#64)
    (limit : s.reg 28#5 = s.reg 7#5 + 128#64)
    (valid : (s.reg 7#5).toNat + 128 < 2^64) :
    PointSelectPlacement s := by
  have one (n : Nat) (bound : n < 16) (prior : SelectPrefix s (selectLoop s n) base) :
      SegmentAccess pointSelectImage pointSelectWord (selectLoop s n) (selectLoop s (n + 1)) := by
    let u := selectLoop s n
    have view := selectLoop_effect s bit mask limit valid n (by omega)
    have stagePC : u.pc = base + 222#64 := by
      rw [show u.pc = _ from view.pc, if_pos bound, BitVec.add_zero, pc]
    have current := prior.area.slice (8 * n) 8 (by omega) (by omega) (by decide)
    have next := prior.area.slice (8 * n + 128) 8 (by omega) (by omega) (by decide)
    rw [← view.cursor] at current
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← view.cursor] at next
    exact selectWord_fromText prior.text stagePC even current next
  have prefixes (n : Nat) (bound : n ≤ 16) : SelectPrefix s (selectLoop s n) base := by
    induction n with
    | zero => exact ⟨text, area⟩
    | succ n ih =>
      have previous := ih (by omega)
      have run := one n (by omega) previous
      refine ⟨previous.text.segment run (by decide +kernel) rfl, ?_⟩
      exact previous.area.copy (execute_perm pointSelectWord (selectLoop s n))
        (fun p w => (execute_grants pointSelectWord (selectLoop s n) p w).2)
  exact ⟨fun n => one n n.isLt (prefixes n (by have h := n.isLt; omega))⟩

end Crypto.Ed25519.PublicKey.RISCV64
