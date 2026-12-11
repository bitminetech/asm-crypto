import Proofs.SHA512Blocks.RISCV64OrdinaryTailEntry
import Proofs.SHA512OneShot.RISCV64TailCopy
import Proofs.Poly1305.RISCV64BlocksGrants

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText segmentFromLoadedText forwardEven)

private abbrev image := Crypto.SHA512CallerRebindImage.RISCV64.update
private abbrev imageBytes := Crypto.Keccak256.byteLength image + 2
open Crypto.SHA512OneShot.RISCV64 (runTailCopy_result)

structure TailCopyMemory (base : Addr) (s : CPU) (total : Nat) (refill : Bool := false) : Prop where
  text : CallerText image base imageBytes s
  pc : s.pc = base + (if refill then 86#64 else 170#64)
  even : s.pc.toNat % 2 = 0
  fit : total ≤ 128
  count : s.reg 6#5 = BitVec.ofNat 64 total
  separate : ∀ j < total, total ≤ (s.reg 9#5 + BitVec.ofNat 64 j - s.reg 7#5).toNat
  source : 0 < total → RAMWindow (s.reg 9#5) total
  target : 0 < total → RAMWindow (s.reg 7#5) total
  readable : ∀ j < total, s.mem.canRead (s.reg 9#5 + BitVec.ofNat 64 j) 1 = true
  writable : ∀ j < total, s.mem.canWrite (s.reg 7#5 + BitVec.ofNat 64 j) 1 = true

private theorem copyRights (s : CPU) (n : Nat) (p : Addr) :
    (runSeedCopy s n).mem.canWrite p 1 = s.mem.canWrite p 1 ∧
      (s.mem.canRead p 1 = true → (runSeedCopy s n).mem.canRead p 1 = true) := by
  induction n with
  | zero => exact ⟨rfl, id⟩
  | succ n ih =>
    have step := execute_grants seedCopyCycle (runSeedCopy s n) p 1
    exact ⟨step.1.trans ih.1, fun h => step.2 (ih.2 h)⟩

private theorem moveEvents (s : CPU) :
    dataEvents seedCopyMove s = [.read (s.reg 9#5) .byte, .write (s.reg 7#5) .byte] := by
  simp (config := {decide := true}) [seedCopyMove, dataEvents, Crypto.SHA512Block.RISCV64.scalar, Op.step, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    CPU.advance, CPU.put, CPU.reg]

set_option maxRecDepth 8192 in
theorem copyGuard_fromText {base : Addr} {s : CPU} {total : Nat} {refill : Bool} (entry : TailCopyMemory base s total refill)
    (n : Nat) (bound : n ≤ total) (text : CallerText image base imageBytes (runSeedCopy s n)) :
    SegmentAccess seedCopyGuardImage [seedCopyGuard] (runSeedCopy s n) (seedCopyAfterGuard (runSeedCopy s n)) := by
  let run := runSeedCopy s n
  have cursor := runTailCopy_result s total entry.fit entry.count entry.separate n bound
  let index := if refill then 31 else 59
  have split : image.take index ++ seedCopyGuardImage ++ image.drop (index + 1) = image := by
    cases refill <;> decide +kernel
  have location : (if refill then 86#64 else 170#64) =
      BitVec.ofNat 64 (Crypto.Keccak256.byteLength (image.take index)) := by cases refill <;> rfl
  exact segmentFromLoadedText base (image.take index) seedCopyGuardImage (image.drop (index + 1)) [seedCopyGuard]
    (cursor.pc.trans (entry.pc.trans (congrArg (base + ·) location))) ((congrArg (fun p : Addr => p.toNat % 2) cursor.pc).trans entry.even)
    (by rw [split]; exact text.loaded) imageBytes text.ram text.exec (by cases refill <;> decide +kernel)
    (by cases refill <;> unfold ChunkPacked <;> decide +kernel) (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)

set_option maxRecDepth 8192 in
theorem copyMove_fromText {base : Addr} {s : CPU} {total : Nat} {refill : Bool} (entry : TailCopyMemory base s total refill) (n : Fin total)
    (text : CallerText image base imageBytes (seedCopyAfterGuard (runSeedCopy s n.val))) :
    SegmentAccess seedCopyMoveImage seedCopyMove (seedCopyAfterGuard (runSeedCopy s n.val))
      (execute seedCopyMove (seedCopyAfterGuard (runSeedCopy s n.val))) := by
  let run := runSeedCopy s n.val
  let current := seedCopyAfterGuard run
  have cursor := runTailCopy_result s total entry.fit entry.count entry.separate n.val (by have := n.isLt; omega)
  have nonzero : run.reg 6#5 ≠ 0#64 := by
    rw [show run.reg 6#5 = _ from cursor.count]
    intro zero
    have h := congrArg BitVec.toNat zero
    have fit := entry.fit
    have small := n.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : total - n.val < 2^64)] at h
    change total - n.val = 0 at h
    omega
  have gate : current = run.advance 4 := seedCopyGuard_more run nonzero
  have line : current.pc = base + BitVec.ofNat 64 (Crypto.Keccak256.byteLength (image.take (if refill then 32 else 60))) := by
    rw [gate, Crypto.RISCV64.pc_advance, show run.pc = _ from cursor.pc, entry.pc, BitVec.add_assoc]
    cases refill <;> rfl
  have even : current.pc.toNat % 2 = 0 := by
    rw [gate, Crypto.RISCV64.pc_advance, show run.pc = _ from cursor.pc]
    exact forwardEven s.pc 4 entry.even (by decide)
  have src : current.reg 9#5 = s.reg 9#5 + BitVec.ofNat 64 n.val := by
    rw [gate, Crypto.RISCV64.reg_advance]
    exact cursor.source
  have dst : current.reg 7#5 = s.reg 7#5 + BitVec.ofNat 64 n.val := by
    rw [gate, Crypto.RISCV64.reg_advance]
    exact cursor.target
  have mem : current.mem = run.mem := by rw [gate, Crypto.RISCV64.memory_advance]
  let index := if refill then 32 else 60
  have split : image.take index ++ seedCopyMoveImage ++ image.drop (index + 6) = image := by
    cases refill <;> decide +kernel
  have grant (a : Access) (h : a ∈ dataEvents seedCopyMove current) :
      a.permitted current.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [moveEvents, src, dst] at h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨by simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one, mem] using
          (copyRights s n.val _).2 (entry.readable n.val n.isLt),
        (entry.source (Nat.zero_lt_of_lt n.isLt)).offset (k := n.val) (size := 1) (by have := n.isLt; omega) (by decide)⟩
    · have canWrite : run.mem.canWrite (s.reg 7#5 + BitVec.ofNat 64 n.val) 1 = true :=
        (copyRights s n.val _).1.trans (entry.writable n.val n.isLt)
      exact ⟨by simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one, mem] using canWrite,
        (entry.target (Nat.zero_lt_of_lt n.isLt)).offset (k := n.val) (size := 1) (by have := n.isLt; omega) (by decide)⟩
  exact segmentFromLoadedText base (image.take index) seedCopyMoveImage (image.drop (index + 6)) seedCopyMove
    line even (by rw [split]; exact text.loaded) imageBytes text.ram text.exec (by cases refill <;> decide +kernel)
    (by cases refill <;> unfold ChunkPacked <;> decide +kernel) (fun a h => (grant a h).1) (fun a h => (grant a h).2)

set_option maxRecDepth 8192 in
theorem seedCopy_keepsText {base : Addr} {s : CPU} {total : Nat} {refill : Bool} (entry : TailCopyMemory base s total refill) (n : Nat) (bound : n ≤ total) :
    CallerText image base imageBytes (runSeedCopy s n) := by
  induction n with
  | zero => exact entry.text
  | succ n ih =>
    have before := ih (by omega)
    have guard := copyGuard_fromText entry n (by omega) before
    have atMove := before.segment guard (by decide +kernel) rfl
    have move := copyMove_fromText entry ⟨n, by omega⟩ atMove
    exact move_then_jump s n ▸ atMove.segment move (by decide +kernel) rfl

end Crypto.SHA512Blocks.RISCV64.Caller
