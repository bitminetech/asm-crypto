import Proofs.BlsFpPow.RISCVStandardCopyLoop

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op execute copyLoop)

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)
open Crypto.BlsFp12Conjugate.RISCV64 (source target)
open Crypto.Poly1305.RISCV64 (scalar)

def copyEvents (pc src dst : Addr) : List (List Access) :=
  [[.fetch pc 4, .read src .double], [.fetch (pc + 4#64) 4, .write dst .double],
   [.fetch (pc + 8#64) 2], [.fetch (pc + 10#64) 2], [.fetch (pc + 12#64) 2], [.fetch (pc + 14#64) 4]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem copy_iteration_observations (s : CPU) :
    observations copyLoop s = copyEvents s.pc (source s) (target s) := by
  simp (config := {decide := true}) [observations, copyLoop, copyEvents, source, target, Op.accesses, Op.step,
    scalar, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.advance,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.write, Crypto.RISCV64.CPU.reg,
    Vector.getElem_set, BitVec.add_assoc]

def repeatedCopyEvents (pc src dst : Addr) : Nat → List (List Access)
  | 0 => []
  | n + 1 => repeatedCopyEvents pc src dst n ++
      copyEvents pc (src + BitVec.ofNat 64 (8 * n)) (dst + BitVec.ofNat 64 (8 * n))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4400000 in
theorem run_copy_exact {base : Addr} (c : Invocation base) (site : CopySite) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) (counter : s.reg 7#5 = 6#64)
    (code : Code base s) (place : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base s.mem)
    (data : CopyWindows s) (n : Nat) (fits : n ≤ 6) :
    Serial base s (repeatedCopyEvents s.pc (source s) (target s) n) (runCopy s n) ∧ Copied s (runCopy s n) n := by
  induction n with
  | zero =>
    exact ⟨.nil _, copy_effect s counter data.output.extent data.input.extent data.disjoint 0 (by decide)⟩
  | succ n ih =>
    obtain ⟨before, copied⟩ := ih (by omega)
    let mid := runCopy s n
    have stays : mid.pc = s.pc := by rw [copied.pc, if_neg (by omega : n ≠ 6)]
    have nextPC := stays.trans pc
    have inBounds : 8 * n + 8 ≤ 48 := by omega
    have laneRead := data.input.readable _ _ (fun p h => before.keeps_read p 1 (data.read p h))
      (8 * n) (by omega) inBounds
    have pastWrite (p : Addr) (h : (Crypto.BlsFp12Conjugate.copiedRegion (target s) 6).Contains p) :
        mid.mem.canWrite p 1 = true := by
      rw [mem_write_stable before.keeps_permission]
      exact data.write p h
    have laneWrite := data.output.writable _ _ pastWrite (8 * n) (by omega) inBounds
    change (Access.read (source s + BitVec.ofNat 64 (8 * n)) .double).permitted mid.mem = true ∧ _ at laneRead
    change (Access.write (target s + BitVec.ofNat 64 (8 * n)) .double).permitted mid.mem = true ∧ _ at laneWrite
    have final := copy_iteration_path c site mid nextPC (before.keeps_own_code code place) (before.keeps_placement place)
      (copied.source.symm ▸ laneRead.1) (copied.destination.symm ▸ laneWrite.1)
      (copied.source.symm ▸ laneRead.2) (copied.destination.symm ▸ laneWrite.2)
    have observed : observations copyLoop mid = copyEvents s.pc
        (source s + BitVec.ofNat 64 (8 * n)) (target s + BitVec.ofNat 64 (8 * n)) := by
      rw [copy_iteration_observations, stays, copied.source, copied.destination]
    exact ⟨before.append (observed ▸ final), copy_effect s counter data.output.extent data.input.extent data.disjoint _ fits⟩

end Crypto.BlsFpPow.RISCV64.Standard
