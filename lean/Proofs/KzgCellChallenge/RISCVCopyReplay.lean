import Proofs.KzgCellChallenge.RISCVCopy
import Proofs.Poly1305.RISCV64BlocksGrants

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.RISCV64
open Crypto.Poly1305.RISCV64 (Replay execute loaded CodeGrants DataGrants checkFragment fragment_replay
  data_grants_of_events dataEvents)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)

def copyOps := copyBlock.map liftInstruction

theorem exact_copy_fragment (image : Image) (start : Nat) (site : start ∈ copyStarts) :
    checkFragment image.chunks start copyOps = true := by
  simp only [copyStarts, List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with rfl | rfl | rfl <;> cases image <;> decide +kernel

theorem copy_exec (s : CPU) : execute copyOps s = run copyBlock s := by rfl

set_option maxRecDepth 8192 in
theorem copy_events (s : CPU) :
    dataEvents copyOps s = [.read (s.reg 14#5) .double, .write (s.reg 22#5) .double] := by
  simp (config := {decide := true}) [dataEvents, copyOps, copyBlock, liftInstruction, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, BitVec.add_assoc]

structure CopyRights (s : CPU) (words : Nat) : Prop where
  reads : ∀ i < words, s.mem.canRead (s.reg 14#5 + BitVec.ofNat 64 (8 * i)) 8 = true
  writes : ∀ i < words, s.mem.canWrite (s.reg 22#5 + BitVec.ofNat 64 (8 * i)) 8 = true
  srcAligned : (s.reg 14#5).toNat % 8 = 0
  dstAligned : (s.reg 22#5).toNat % 8 = 0
  separate : ∀ i < 8 * words, 8 * words ≤ (s.reg 14#5 + BitVec.ofNat 64 i - s.reg 22#5).toNat

private theorem aligned_offset (p : Addr) (n : Nat) (aligned : p.toNat % 8 = 0) :
    (p + BitVec.ofNat 64 (8 * n)).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

def copyRounds : Nat → List Crypto.Poly1305.RISCV64.Op
  | 0 => []
  | n + 1 => copyRounds n ++ copyOps

theorem copy_rounds_exec (s : CPU) (n : Nat) : execute (copyRounds n) s = copies s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copyRounds, Crypto.Poly1305.RISCV64.execute_append, ih, copy_exec]
    rfl

theorem copy_replayed {image : Image} {base : Addr} {start : Nat} (site : start ∈ copyStarts)
    {s : CPU} (pc : s.pc = base + BitVec.ofNat 64 start) (code : loaded image.chunks base s)
    (exec : CodeGrants image.chunks base s) (words : Nat) (positive : 0 < words) (bound : 8 * words < 2 ^ 64)
    (count : s.reg 15#5 = BitVec.ofNat 64 (8 * words)) (rights : CopyRights s words)
    (passes : Nat) (within : passes ≤ words) :
    ∃ trace, Replay image.chunks base s (copyRounds passes) trace (copies s passes) := by
  induction passes with
  | zero => exact ⟨[], .nil s⟩
  | succ n ih =>
    obtain ⟨front, prior⟩ := ih (by omega)
    let now := copies s n
    have copied := copy_prefix s words n positive bound (by omega) count rights.separate
    have atStart : now.pc = base + BitVec.ofNat 64 start := by
      change (copies s n).pc = _
      rw [copied.pc, if_neg (by omega)]
      change s.pc + 0#64 = _
      simpa only [BitVec.add_zero] using pc
    have data : DataGrants copyOps now := by
      apply data_grants_of_events
      rw [copy_events, copied.source, copied.dest]
      intro access mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
        refine ⟨aligned_offset _ _ rights.srcAligned, ?_⟩
        rw [copied.memory]
        exact writeWords_canRead _ _ _ _ _ _ (rights.reads n (by omega))
      · simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
        refine ⟨aligned_offset _ _ rights.dstAligned, ?_⟩
        rw [copied.memory, writeWords_canWrite]
        exact rights.writes n (by omega)
    obtain ⟨keep, allowed⟩ := prior.keeps_code code exec
    obtain ⟨back, last⟩ := fragment_replay (exact_copy_fragment image start site) atStart keep allowed data
    rw [copy_exec] at last
    exact ⟨front ++ back, prior.append last⟩

end Crypto.Kzg.CellChallenge.RISCV64
