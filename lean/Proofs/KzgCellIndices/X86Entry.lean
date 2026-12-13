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
    (pc : s.rip = base + 3#64) (fits : n < 2 ^ 64)
    (count : s.regs.get .rsi = BitVec.ofNat 64 n) (live : s.ms = none)
    (imageLoaded : loaded instructions base s) (codeRights : CodeAuthority instructions base a)
    (loopTarget : canonical (base + 8#64) = true) (successTarget : canonical (base + 27#64) = true)
    (errorTarget : canonical (base + 33#64) = true)
    (returnTarget : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (returnRead : DataPermitted a ⟨false, s.regs.get .rsp, 8⟩)
    (reads : ∀ j < n, DataPermitted a ⟨false, s.regs.get .rdi + BitVec.ofNat 64 (8 * j), 8⟩) :
    let indices := inputs (s.mem.readSize .q) (s.regs.get .rdi) n
    let out := execute (invocationCode indices) s
    ∃ events, Replay instructions base a s (invocationCode indices) events out ∧
      Outcome s out (check indices) ∧ platformState out = platformState s ∧
      ∀ r : Fin 6, out.regs.get (savedReg r) = s.regs.get (savedReg r) := by
  let next := execute [emptyTest, emptyJump] s
  obtain ⟨regs, mem, afterLive, afterPC⟩ := empty_branch s live (by rw [pc, BitVec.add_assoc]; exact successTarget)
  have checked : checkFragment instructions 3 [emptyTest, emptyJump] = true := fragments_checked.1
  obtain ⟨frontEvents, front⟩ := fragment_replay checked (by simpa using pc) imageLoaded codeRights (emptyData s a) afterLive
  have nextPC : next.rip = base + (if n = 0 then 27 else 8) := by
    rw [afterPC, pc, count, BitVec.add_assoc]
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


def loadCount : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi }), 3⟩

def loadedCount (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .rsi)

def afterCount (s : Cpu) : Cpu :=
  {s with rip := s.rip + 3, regs := s.regs.set .rsi (loadedCount s)}

theorem count_effect (s : Cpu) (live : s.ms = none) : X86.step loadCount s = afterCount s := by
  simp [X86.step, loadCount, afterCount, loadedCount, Op.lockIllegal, Cpu.stopped, live,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Ea.addr,
    Ea.offset, Operand.isMem, wellFormed2, Value.writeView, Value.trunc]

theorem count_accesses (s : Cpu) :
    Crypto.Poly1305.X86_64.localAccesses s loadCount = some [⟨false, s.regs.get .rsi, 8⟩] := by
  simp [Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, loadCount, Ea.addr, Ea.offset, Size.bytes]

def pointerCode (indices : List IndexBytes) : List Instr :=
  loadCount :: invocationCode indices

theorem pointer_native {base : Val} (s : Cpu) (a : Authority)
    (pc : s.rip = base) (live : s.ms = none)
    (imageLoaded : loaded instructions base s) (codeRights : CodeAuthority instructions base a)
    (loopTarget : canonical (base + 8#64) = true) (successTarget : canonical (base + 27#64) = true)
    (errorTarget : canonical (base + 33#64) = true)
    (returnTarget : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (returnRead : DataPermitted a ⟨false, s.regs.get .rsp, 8⟩)
    (countRead : DataPermitted a ⟨false, s.regs.get .rsi, 8⟩)
    (reads : ∀ j < (loadedCount s).toNat,
      DataPermitted a ⟨false, s.regs.get .rdi + BitVec.ofNat 64 (8 * j), 8⟩) :
    let indices := inputs (s.mem.readSize .q) (s.regs.get .rdi) (loadedCount s).toNat
    let out := execute (pointerCode indices) s
    ∃ events, Replay instructions base a s (pointerCode indices) events out ∧
      Outcome s out (check indices) ∧ platformState out = platformState s ∧
      ∀ r : Fin 6, out.regs.get (savedReg r) = s.regs.get (savedReg r) := by
  let next := afterCount s
  have nextLive : next.ms = none := live
  have nextPC : next.rip = base + 3#64 := by change s.rip + 3#64 = _; rw [pc]
  have nextRsp : next.regs.get .rsp = s.regs.get .rsp := by simp [next, afterCount, Regs.get_set_ne]
  have nextPtr : next.regs.get .rdi = s.regs.get .rdi := by simp [next, afterCount, Regs.get_set_ne]
  have nextMem : next.mem = s.mem := rfl
  have counted : next.regs.get .rsi = BitVec.ofNat 64 (loadedCount s).toNat := by
    simp [next, afterCount]
  have firstCode : checkFragment instructions 0 [loadCount] = true := by decide +kernel
  have firstRight : Crypto.Poly1305.X86_64.DataGrants a [loadCount] s := by
    refine ⟨⟨_, count_accesses s, ?_⟩, trivial⟩
    intro access hit
    obtain rfl := List.mem_singleton.mp hit
    exact countRead
  have stepped : execute [loadCount] s = next := by
    simpa only [execute, List.foldl_cons, List.foldl_nil] using count_effect s live
  obtain ⟨left, before⟩ := fragment_replay firstCode (by simpa using pc) imageLoaded codeRights
    firstRight (stepped.symm ▸ nextLive)
  rw [stepped] at before
  obtain ⟨right, tail, result, platform, frame⟩ := native next a _ nextPC (loadedCount s).isLt
    counted nextLive imageLoaded codeRights loopTarget successTarget errorTarget
    (by simpa only [nextMem, nextRsp] using returnTarget)
    (by simpa only [nextRsp] using returnRead)
    (by simpa only [nextPtr] using reads)
  simp only [nextMem, nextPtr] at tail result platform frame
  let indices := inputs (s.mem.readSize .q) (s.regs.get .rdi) (loadedCount s).toNat
  change ∃ e, Replay instructions base a s ([loadCount] ++ invocationCode indices) e
    (execute ([loadCount] ++ invocationCode indices) s) ∧ _
  have finished : execute (pointerCode indices) s = execute (invocationCode indices) next := by
    change execute ([loadCount] ++ invocationCode indices) s = _
    rw [execute_append, stepped]
  change ∃ e, Replay instructions base a s (pointerCode indices) e (execute (pointerCode indices) s) ∧
    Outcome s (execute (pointerCode indices) s) (check indices) ∧
    platformState (execute (pointerCode indices) s) = platformState s ∧
    ∀ r : Fin 6, (execute (pointerCode indices) s).regs.get (savedReg r) = s.regs.get (savedReg r)
  rw [finished]
  refine ⟨left ++ right, ?_, result.prepend nextRsp nextMem, platform, ?_⟩
  · exact before.append tail
  · intro r
    rw [frame]
    have distinct (i : Fin 6) : savedReg i ≠ .rsi := by decide +revert
    simp [next, afterCount, Regs.get_set_ne, Ne.symm (distinct r)]

end Crypto.KzgCellIndices.X86_64
