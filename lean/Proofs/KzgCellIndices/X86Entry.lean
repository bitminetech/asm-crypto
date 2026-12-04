import Proofs.KzgCellIndices.X86Native
import Proofs.KzgCellIndices.X86Frame

namespace Crypto.KzgCellIndices.X86_64

open X86 Crypto.Baseline
open Crypto.Reference.KzgCellIndices
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (Replay loaded CodeAuthority DataPermitted checkFragment fragment_replay execute_append)
open Crypto.X86_64 (platformState savedReg)

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem native {base : Val} (s : Cpu) (a : Authority) (n : Nat)
    (pc : s.rip = base) (fits : n < 2 ^ 64)
    (count : s.regs.get .rsi = BitVec.ofNat 64 n) (live : s.ms = none)
    (imageLoaded : loaded instructions base s) (codeRights : CodeAuthority instructions base a)
    (loopTarget : canonical (base + 5#64) = true) (successTarget : canonical (base + 24#64) = true)
    (errorTarget : canonical (base + 30#64) = true)
    (returnTarget : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (returnRead : DataPermitted a ⟨false, s.regs.get .rsp, 8⟩)
    (reads : ∀ j < n, DataPermitted a ⟨false, s.regs.get .rdi + BitVec.ofNat 64 (8 * j), 8⟩) :
    let indices := inputs (s.mem.readSize .q) (s.regs.get .rdi) n
    let out := execute (invocationCode indices) s
    ∃ events, Replay instructions base a s (invocationCode indices) events out ∧
      Outcome s out (check indices) ∧ platformState out = platformState s ∧
      ∀ r : Fin 6, out.regs.get (savedReg r) = s.regs.get (savedReg r) := by
  let next := execute [emptyTest, emptyJump] s
  obtain ⟨regs, mem, afterLive, afterPC⟩ := empty_branch s live (by rwa [pc])
  have checked : checkFragment instructions 0 [emptyTest, emptyJump] = true := fragments_checked.1
  obtain ⟨frontEvents, front⟩ := fragment_replay checked (by simpa using pc) imageLoaded codeRights (emptyData s a) afterLive
  have nextPC : next.rip = base + (if n = 0 then 24 else 5) := by
    rw [afterPC, pc, count]
    by_cases empty : n = 0
    · subst n; rfl
    · have nz : BitVec.ofNat 64 n ≠ 0#64 := by
        intro zero
        have same := congrArg BitVec.toNat zero
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, BitVec.toNat_zero] at same
        exact empty same
      simp [empty, nz]
  have nextMem : next.mem = s.mem := mem
  have nextRegs : next.regs = s.regs := regs
  have nextImage : loaded instructions base next := by unfold loaded; rwa [nextMem]
  have nextCount : next.regs.get .rsi = BitVec.ofNat 64 n := by rwa [nextRegs]
  have nextReturn : canonical (next.mem.readSize .q (next.regs.get .rsp)) = true := by rwa [nextMem, nextRegs]
  have nextSlot : DataPermitted a ⟨false, next.regs.get .rsp, 8⟩ := by rwa [nextRegs]
  have nextReads : ∀ j < n, DataPermitted a ⟨false, next.regs.get .rdi + BitVec.ofNat 64 (8 * j), 8⟩ := by
    simpa only [nextRegs] using reads
  obtain ⟨tailEvents, tail⟩ := scan_replay next a n nextPC fits nextCount afterLive nextImage codeRights
    loopTarget errorTarget nextReturn nextSlot nextReads
  have effect := scan_outcome base n next fits nextCount afterLive nextPC loopTarget errorTarget nextReturn
  let indices := inputs (s.mem.readSize .q) (s.regs.get .rdi) n
  have sameInputs : inputs (next.mem.readSize .q) (next.regs.get .rdi) n = indices := by rw [nextMem, nextRegs]
  simp only [sameInputs] at tail effect
  let ops := invocationCode indices
  have subset : ∀ i ∈ ops, i ∈ code := fun i used => invocation_member indices used
  have combined : execute ops s = execute (scanCode indices) next := execute_append _ _ _
  refine ⟨frontEvents ++ tailEvents, ?_, ?_, frame_platform ops s subset, frame_saved ops s subset⟩
  · change Replay instructions base a s ops _ (execute ops s)
    rw [combined]
    exact front.append tail
  · change Outcome s (execute ops s) (check indices)
    rw [combined]
    exact effect.prepend (congrArg (·.get .rsp) regs) mem

end Crypto.KzgCellIndices.X86_64
