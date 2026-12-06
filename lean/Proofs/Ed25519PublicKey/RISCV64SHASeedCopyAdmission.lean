import Proofs.Ed25519PublicKey.RISCV64SHAUpdateControlAdmission

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64

private abbrev image := Crypto.SHA512SeedImage.RISCV64.update

structure SHASeedCopyMemory (base : Addr) (s : CPU) : Prop where
  text : CallerText image base 208 s
  pc : s.pc = base + 154#64
  even : s.pc.toNat % 2 = 0
  count : s.reg 6#5 = 32#64
  separate : ∀ j < 32, 32 ≤ (s.reg 9#5 + BitVec.ofNat 64 j - s.reg 7#5).toNat
  source : RAMWindow (s.reg 9#5) 32
  target : RAMWindow (s.reg 7#5) 32
  readable : ∀ j < 32, s.mem.canRead (s.reg 9#5 + BitVec.ofNat 64 j) 1 = true
  writable : ∀ j < 32, s.mem.canWrite (s.reg 7#5 + BitVec.ofNat 64 j) 1 = true

private theorem moveEvents (s : CPU) :
    dataEvents seedCopyMove s = [.read (s.reg 9#5) .byte, .write (s.reg 7#5) .byte] := by
  simp (config := {decide := true}) [seedCopyMove, dataEvents, Crypto.SHA512Block.RISCV64.scalar, Op.step, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    CPU.advance, CPU.put, CPU.reg]

theorem copyRights (s : CPU) (n : Nat) (p : Addr) :
    (runSeedCopy s n).mem.canWrite p 1 = s.mem.canWrite p 1 ∧
      (s.mem.canRead p 1 = true → (runSeedCopy s n).mem.canRead p 1 = true) := by
  induction n with
  | zero => exact ⟨rfl, id⟩
  | succ n ih =>
    have step := execute_grants seedCopyCycle (runSeedCopy s n) p 1
    exact ⟨step.1.trans ih.1, fun h => step.2 (ih.2 h)⟩

set_option maxRecDepth 8192 in
private theorem copyGuard_fromText {base : Addr} {s : CPU} (entry : SHASeedCopyMemory base s)
    (n : Nat) (bound : n ≤ 32) (text : CallerText image base 208 (runSeedCopy s n)) :
    SegmentAccess seedCopyGuardImage [seedCopyGuard] (runSeedCopy s n) (seedCopyAfterGuard (runSeedCopy s n)) := by
  let run := runSeedCopy s n
  have cursor := runSeedCopy_result s entry.count entry.separate n bound
  have split : image.take 53 ++ seedCopyGuardImage ++ image.drop 54 = image := by decide +kernel
  exact segmentFromLoadedText base (image.take 53) seedCopyGuardImage (image.drop 54) [seedCopyGuard]
    (cursor.pc.trans entry.pc) ((congrArg (fun p : Addr => p.toNat % 2) cursor.pc).trans entry.even)
    (by rw [split]; exact text.loaded) 208 text.ram text.exec (by decide +kernel)
    (by unfold ChunkPacked; decide +kernel) (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)

set_option maxRecDepth 8192 in
private theorem copyMove_fromText {base : Addr} {s : CPU} (entry : SHASeedCopyMemory base s) (n : Fin 32)
    (text : CallerText image base 208 (seedCopyAfterGuard (runSeedCopy s n.val))) :
    SegmentAccess seedCopyMoveImage seedCopyMove (seedCopyAfterGuard (runSeedCopy s n.val))
      (execute seedCopyMove (seedCopyAfterGuard (runSeedCopy s n.val))) := by
  let run := runSeedCopy s n.val
  let current := seedCopyAfterGuard run
  have cursor := runSeedCopy_result s entry.count entry.separate n.val (by have := n.isLt; omega)
  have nonzero : run.reg 6#5 ≠ 0#64 := by
    rw [show run.reg 6#5 = _ from cursor.count]
    exact (show ∀ i : Fin 32, BitVec.ofNat 64 (32 - i.val) ≠ 0#64 by decide +kernel) n
  have gate : current = run.advance 4 := seedCopyGuard_more run nonzero
  have line : current.pc = base + 158#64 := by
    rw [gate, Crypto.RISCV64.pc_advance, show run.pc = _ from cursor.pc, entry.pc, BitVec.add_assoc]
    rfl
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
  have split : image.take 54 ++ seedCopyMoveImage ++ image.drop 60 = image := by decide +kernel
  have grant (a : Access) (h : a ∈ dataEvents seedCopyMove current) :
      a.permitted current.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [moveEvents, src, dst] at h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨by simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one, mem] using
          (copyRights s n.val _).2 (entry.readable n.val n.isLt),
        entry.source.offset (k := n.val) (size := 1) (by have := n.isLt; omega) (by decide)⟩
    · have canWrite : run.mem.canWrite (s.reg 7#5 + BitVec.ofNat 64 n.val) 1 = true :=
        (copyRights s n.val _).1.trans (entry.writable n.val n.isLt)
      exact ⟨by simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one, mem] using canWrite,
        entry.target.offset (k := n.val) (size := 1) (by have := n.isLt; omega) (by decide)⟩
  exact segmentFromLoadedText base (image.take 54) seedCopyMoveImage (image.drop 60) seedCopyMove
    line even (by rw [split]; exact text.loaded) 208 text.ram text.exec (by decide +kernel)
    (by unfold ChunkPacked; decide +kernel) (fun a h => (grant a h).1) (fun a h => (grant a h).2)

set_option maxRecDepth 8192 in
theorem seedCopy_keepsText {base : Addr} {s : CPU} (entry : SHASeedCopyMemory base s) (n : Nat) (bound : n ≤ 32) :
    CallerText image base 208 (runSeedCopy s n) := by
  induction n with
  | zero => exact entry.text
  | succ n ih =>
    have before := ih (by omega)
    have guard := copyGuard_fromText entry n (by omega) before
    have atMove := before.segment guard (by decide +kernel) rfl
    have move := copyMove_fromText entry ⟨n, by omega⟩ atMove
    exact move_then_jump s n ▸ atMove.segment move (by decide +kernel) rfl

set_option maxRecDepth 8192 in
theorem seedCopy_fromMemory {base : Addr} {s : CPU} (entry : SHASeedCopyMemory base s) :
    SeedCopyPlacement s := by
  have text := seedCopy_keepsText entry
  refine ⟨fun n => copyGuard_fromText entry n.val (by have := n.isLt; omega) (text n.val (by have := n.isLt; omega)), ?_⟩
  intro n
  have before := text n.val (by have := n.isLt; omega)
  have guard := copyGuard_fromText entry n.val (by have := n.isLt; omega) before
  exact copyMove_fromText entry n (before.segment guard (by decide +kernel) rfl)

end Crypto.Ed25519.PublicKey.RISCV64
