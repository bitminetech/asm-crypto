import Proofs.KzgChallenge.RISCVFetched
import Proofs.HMACSHA256.ARM64Memory
import Proofs.Poly1305.RISCV64TraceFlow

set_option autoImplicit false

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Poly1305.RISCV64 (Op DataGrants CodeGrants Replay execute loaded observations)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)

inductive CopySite where
  | blob | commitment

def CopySite.fragment : CopySite → Fragment
  | .blob => .blob
  | .commitment => .commitment

def CopySite.offset (site : CopySite) : Nat := site.fragment.offset

def copyCode : List Op := copyBlock.map liftInstruction

theorem copy_decode (image : Image) (site : CopySite) :
    fragmentOps image site.fragment = copyCode := by
  cases image <;> cases site <;> decide +kernel

theorem execute_copy (s : CPU) : execute copyCode s = stepCopy s := by
  rw [← copy_block_effect]
  rfl

theorem copy_granted (s : CPU)
    (source : (s.reg 14#5).toNat % 8 = 0) (dest : (s.reg 13#5).toNat % 8 = 0)
    (read : s.mem.canRead (s.reg 14#5) 8 = true) (write : s.mem.canWrite (s.reg 13#5) 8 = true) :
    DataGrants copyCode s := by
  simp (config := {decide := true}) [DataGrants, copyCode, copyBlock, liftInstruction, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses, Access.permitted,
    Crypto.RISCV64.Width.bytes, Crypto.RISCV64.Width.load, source, dest, read, write]

theorem copy_replay (image : Image) (base : Addr) (site : CopySite) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) (code : loaded image.chunks base s)
    (text : CodeGrants image.chunks base s) (grants : DataGrants copyCode s) :
    ∃ events, Replay image.chunks base s copyCode events (stepCopy s) := by
  have check := copy_decode image site
  rw [← check] at grants
  obtain ⟨events, run⟩ := fetched_fragment image base site.fragment s pc code text grants
  rw [check, execute_copy] at run
  exact ⟨events, run⟩

structure CopyGrants (s : CPU) (count : Nat) : Prop where
  separated : ∀ i < 8 * count, 8 * count ≤ (s.reg 14#5 + BitVec.ofNat 64 i - s.reg 13#5).toNat
  source : (s.reg 14#5).toNat % 8 = 0
  dest : (s.reg 13#5).toNat % 8 = 0
  readable : ∀ i < count, s.mem.canRead (s.reg 14#5 + BitVec.ofNat 64 (8 * i)) 8 = true
  writable : ∀ i < count, s.mem.canWrite (s.reg 13#5 + BitVec.ofNat 64 (8 * i)) 8 = true

private theorem word_offset_aligned (p : Addr) (n : Nat) (aligned : p.toNat % 8 = 0) :
    (p + BitVec.ofNat 64 (8 * n)).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

def copyHistory (s : CPU) : Nat → List (List Access)
  | 0 => []
  | n + 1 => copyHistory s n ++ observations copyCode (copies s n)

set_option maxHeartbeats 2500000 in
theorem copy_loop_fetched (image : Image) (base : Addr) (site : CopySite) (s : CPU)
    (count done : Nat) (positive : 0 < count) (bounded : 8 * count < 2 ^ 64) (fits : done ≤ count)
    (length : s.reg 15#5 = BitVec.ofNat 64 (8 * count)) (grants : CopyGrants s count)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (code : loaded image.chunks base s) (text : CodeGrants image.chunks base s) :
    ∃ ops events, Replay image.chunks base s ops events (copies s done) ∧ events.length = 6 * done ∧ events = copyHistory s done := by
  induction done with
  | zero => exact ⟨[], [], .nil _, rfl, rfl⟩
  | succ done ih =>
    obtain ⟨ops, events, checked, cursors, trace⟩ := ih (by omega)
    let t := copies s done
    have before := copy_prefix s count done positive bounded (by omega) length grants.separated
    have atBlock : t.pc = base + BitVec.ofNat 64 site.offset := by
      rw [before.pc, if_neg (by omega : done ≠ count)]
      simpa using pc
    obtain ⟨nextCode, nextText⟩ := checked.keeps_code code text
    have reads : t.mem.canRead (t.reg 14#5) 8 = true := by
      rw [before.source, before.memory]
      exact writeWords_canRead _ _ _ _ _ _ (grants.readable _ (by omega))
    have writes : t.mem.canWrite (t.reg 13#5) 8 = true := by
      rw [before.dest, before.memory, writeWords_canWrite]
      exact grants.writable _ (by omega)
    obtain ⟨last, ran⟩ := copy_replay image base site t atBlock nextCode nextText
      (copy_granted t (by rw [before.source]; exact word_offset_aligned _ _ grants.source)
        (by rw [before.dest]; exact word_offset_aligned _ _ grants.dest) reads writes)
    have result : stepCopy t = copies s (done + 1) := (copy_block_effect t).symm
    have lastLength : last.length = 6 := by
      rw [ran.event_count]
      rfl
    refine ⟨_, _, checked.append (result ▸ ran), ?_, ?_⟩
    · rw [List.length_append, cursors, lastLength, Nat.mul_succ]
    · rw [trace, ran.observations_eq]
      rfl

end Crypto.Kzg.Challenge.RISCV64
