import Proofs.Ed25519PublicKey.RISCV64BorrowedSegments
import Proofs.Ed25519PublicKey.RISCV64PointSelectSail

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (Addr CPU Access Instruction)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Keccak256 (byteLength)

private theorem selectCertificate (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < pointSelectImage.length) : ChunkImageDecodeAt polyInstruction decodeChunk pointSelectImage m n := by
  apply ed25519pointselectwordDecodeAtStarts m profile
  rw [← Option.some.inj ed25519pointselectwordDecodeStartsComplete]
  exact List.mem_range.mpr bound

def selectEvents (pc cursor : Addr) : List (List Access) :=
  [[.fetch pc 4, .read cursor .double], [.fetch (pc + 4#64) 4, .read (cursor + 128#64) .double],
    [.fetch (pc + 8#64) 4], [.fetch (pc + 12#64) 4], [.fetch (pc + 16#64) 4],
    [.fetch (pc + 20#64) 4, .write cursor .double], [.fetch (pc + 24#64) 2], [.fetch (pc + 26#64) 4]]

private theorem selectWord_observed (s : CPU) : observePolyCode pointSelectWord s = selectEvents s.pc (s.reg 7#5) := by
  simp (config := {decide := true}) [observePolyCode, pointSelectWord, selectEvents, Crypto.SHA512Block.RISCV64.scalar, Op.step, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Instruction.step, Crypto.RISCV64.Op.accesses, CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

def selectorEvents (pc pointer : Addr) : Nat → List (List Access)
  | 0 => []
  | n + 1 => selectorEvents pc pointer n ++ selectEvents pc (pointer + BitVec.ofNat 64 (8 * n))

set_option maxRecDepth 8192 in
theorem selectLoop_borrowedPublic {s : CPU} {scope : BorrowScope} (bit : Bool)
    (mask : s.reg 6#5 = if bit then -1#64 else 0#64)
    (limit : s.reg 28#5 = s.reg 7#5 + 128#64) (valid : (s.reg 7#5).toNat + 128 < 2^64)
    (place : PointSelectPlacement s)
    (code : ∀ j < byteLength pointSelectImage + 2, scope.protected (s.pc + BitVec.ofNat 64 j))
    (entry : ScopedPermissions scope s.mem) :
    BorrowedSailTrace scope.protected s (selectorEvents s.pc (s.reg 7#5) 16) (selectLoop s 16) := by
  have chain (n : Nat) (bound : n ≤ 16) :
      BorrowedSailTrace scope.protected s (selectorEvents s.pc (s.reg 7#5) n) (selectLoop s n) := by
    induction n with
    | zero => exact .nil _
    | succ n ih =>
      let previous := selectLoop s n
      have front := ih (by omega)
      let i : Fin 16 := ⟨n, by omega⟩
      have mid := selectLoop_effect s bit mask limit valid n (by omega)
      have pc : previous.pc = s.pc := by
        rw [show previous.pc = _ from mid.pc, if_pos (by omega : n < 16), BitVec.add_zero]
      have access := place.iterate i
      have checked : checkFragment pointSelectImage 0 pointSelectWord = true := by decide +kernel
      obtain ⟨events, path⟩ := fragment_replay checked (by simp) access.imageBytes access.executable access.grants
      have rights := entry.preserved (front.permissions)
      have held : ∀ j < byteLength pointSelectImage + 2, scope.protected (previous.pc + BitVec.ofNat 64 j) := by
        rw [pc]
        exact code
      have step := BorrowedSailTrace.fromPolyReplay path access.imageBytes access.executable access.placement held rights
        (access.dataRAM events path) (by decide +kernel) selectCertificate
      have observed := (observedPolyReplay path).trans (selectWord_observed previous)
      rw [observed, pc, mid.cursor] at step
      exact front.append step
  exact chain 16 (by decide)

end Crypto.Ed25519.PublicKey.RISCV64
