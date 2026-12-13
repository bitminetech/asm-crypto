import Proofs.KzgCellIndices.ARM64Native
import Proofs.KzgCellIndices.ARM64Frame

namespace Crypto.KzgCellIndices.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline (Address)
open Crypto.Reference.KzgCellIndices
open Crypto.Poly1305.ARM64 (Replay fragment_replay localInstruction)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved decoded_register_frame)

theorem native {base : Address} (s : Arm64.State) (n : Nat)
    (pc : s.pc = base + 4#64) (fits : n < 2 ^ 64) (count : s.readReg64 .x1 = BitVec.ofNat 64 n)
    (imageLoaded : (image base).CodeLoaded s.mem) (running : s.status = .Running)
    (reads : ∀ j < n, s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 (8 * j)) 8 = true) :
    let indices := inputs s.mem.read64 (s.readReg64 .x0) n
    let output := runDecoded (invocationCode indices) s
    ∃ events, Replay (image base) s (invocationCode indices) events output ∧
      Outcome s output (check indices) ∧ RegisterFrame nativeSaved s output := by
  let after := execute guardEmpty s
  have afterState := guard_effect s
  have done : after.status = .Running := by rw [show after = _ from afterState]; exact running
  obtain ⟨_, front⟩ := fragment_replay fragments_checked.1 (by simpa using pc) imageLoaded done
  have afterReg (r : Arm64.Reg) : after.readReg64 r = s.readReg64 r := by
    rw [show after = _ from afterState]
    cases s; cases r <;> rfl
  have afterMem : after.mem = s.mem := by rw [show after = _ from afterState]; rfl
  have afterPC : after.pc = base + (if n = 0 then 28 else 8) := by
    rw [show after = _ from afterState]
    change s.pc + (if s.readReg64 .x1 = 0#64 then 24 else 4) = _
    rw [pc, count, BitVec.add_assoc]
    by_cases empty : n = 0
    · subst n; rfl
    · have nz : BitVec.ofNat 64 n ≠ 0#64 := by
        intro atZero
        have small := congrArg BitVec.toNat atZero
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, BitVec.toNat_zero] at small
        exact empty small
      simp [nz, empty]
  have afterLoaded : (image base).CodeLoaded after.mem := by rwa [afterMem]
  have afterCount : after.readReg64 .x1 = BitVec.ofNat 64 n := (afterReg _).trans count
  have afterReads : ∀ j < n, after.mem.canRead (after.readReg64 .x0 + BitVec.ofNat 64 (8 * j)) 8 = true := by
    simpa only [afterMem, afterReg] using reads
  obtain ⟨_, replay⟩ := scan_replay n after afterPC fits afterCount afterLoaded done afterReads
  have effect := scan_outcome n after fits afterCount afterReads
  have sameInputs : inputs after.mem.read64 (after.readReg64 .x0) n =
      inputs s.mem.read64 (s.readReg64 .x0) n := by rw [afterMem, afterReg]
  simp only [sameInputs] at replay effect
  let indices := inputs s.mem.read64 (s.readReg64 .x0) n
  have firstRegs : RegisterFrame nativeSaved s after :=
    decoded_register_frame nativeSaved [guardEmpty] s (by decide +kernel)
  have finalRegs := firstRegs.trans (scan_frame indices after)
  have sp : after.sp = s.sp := by rw [show after = _ from afterState]; rfl
  exact ⟨_, front.append replay,
    ⟨effect.value, effect.returnTo.trans (afterReg _), effect.memory.trans afterMem,
      effect.stack.trans sp, effect.running.trans (done.trans running.symm)⟩, finalRegs⟩


def loadCount : Arm64.Instr := .ldr .W64 .X64 false .x1 (.Offset .x1 0)

theorem count_fragment : Crypto.Poly1305.ARM64.checkStraightLine image 0 [loadCount] = true := by
  decide +kernel

theorem count_effect (s : Arm64.State)
    (readable : s.mem.canRead (s.readReg64 .x1) 8 = true) :
    execute loadCount s =
      (s.writeReg64 .x1 (s.mem.read64 (s.readReg64 .x1))).advancePC := by
  simp only [Arm64.Reg.x1] at readable
  simp (config := {decide := true}) [loadCount, execute, Arm64.execInstWithSvc, Arm64.execLdr,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.evalAddrMode, Arm64.State.writeReg, Arm64.Memory.readSized, Arm64.Reg.x1, readable]

def loadedCount (s : Arm64.State) : BitVec 64 := s.mem.read64 (s.readReg64 .x1)

def pointerCode (indices : List IndexBytes) : List Arm64.Instr :=
  loadCount :: invocationCode indices

theorem pointer_native {base : Address} (s : Arm64.State) (pc : s.pc = base)
    (imageLoaded : (image base).CodeLoaded s.mem) (running : s.status = .Running)
    (countRead : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (reads : ∀ j < (loadedCount s).toNat,
      s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 (8 * j)) 8 = true) :
    let indices := inputs s.mem.read64 (s.readReg64 .x0) (loadedCount s).toNat
    let output := runDecoded (pointerCode indices) s
    ∃ events, Replay (image base) s (pointerCode indices) events output ∧
      Outcome s output (check indices) ∧ RegisterFrame nativeSaved s output := by
  let mid := execute loadCount s
  have shape : mid = _ := count_effect s countRead
  have midLive : mid.status = .Running := by rw [shape]; exact running
  have midPC : mid.pc = base + 4#64 := by rw [shape]; change s.pc + 4#64 = _; rw [pc]
  have midMem : mid.mem = s.mem := by rw [shape]; rfl
  have midPtr : mid.readReg64 .x0 = s.readReg64 .x0 := by
    rw [shape]
    simp (config := {decide := true}) [Arm64.State.advancePC, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.RegFile.read, Arm64.RegFile.write]
  have midLink : mid.readReg64 .lr = s.readReg64 .lr := by
    rw [shape]
    simp (config := {decide := true}) [Arm64.State.advancePC, Arm64.Reg.lr, Arm64.Reg.x1, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.RegFile.read, Arm64.RegFile.write]
  have midCount : mid.readReg64 .x1 = BitVec.ofNat 64 (loadedCount s).toNat := by
    rw [shape]
    simp [Arm64.State.advancePC, loadedCount, Arm64.Reg.x1, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.RegFile.read, Arm64.RegFile.write]
  have midReads : ∀ j < (loadedCount s).toNat,
      mid.mem.canRead (mid.readReg64 .x0 + BitVec.ofNat 64 (8 * j)) 8 = true := by
    simpa only [midMem, midPtr] using reads
  obtain ⟨_, first⟩ := fragment_replay count_fragment (by simpa using pc) imageLoaded midLive
  obtain ⟨_, tail, result, regs⟩ := native mid _ midPC (loadedCount s).isLt midCount
    (by rwa [midMem]) midLive midReads
  simp only [midMem, midPtr] at tail result regs
  have sp : mid.sp = s.sp := by rw [shape]; rfl
  have saved := decoded_register_frame nativeSaved [loadCount] s (by decide +kernel)
  exact ⟨_, first.append tail,
    ⟨result.value, result.returnTo.trans midLink, result.memory.trans midMem,
      result.stack.trans sp, result.running.trans (midLive.trans running.symm)⟩,
    saved.trans regs⟩

end Crypto.KzgCellIndices.ARM64
