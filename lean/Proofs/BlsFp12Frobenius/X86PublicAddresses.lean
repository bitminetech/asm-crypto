import Proofs.BlsFp12Frobenius.X86PublicPure

namespace Crypto.BlsFp12Frobenius.X86_64

variable [FeatureProfile]

open X86
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute relative fromReg)

private def poolInstruction : Instr := ⟨.lea .q .rax (relative (BitVec.ofInt 64 (x86PositionsDelta - 37))), 7⟩
private def copyArgs : List Instr :=
  [⟨.lea .q .r8 {base := some .rbp, index := some .r14}, 5⟩,
   ⟨.lea .q .rcx (fromReg .r8), 3⟩, ⟨.lea .q .rdx (fromReg .rsp), 4⟩]

def indexEvents (base : Val) (i : Fin 6) : List Event :=
  [(base + 30#64, poolInstruction, []),
   (base + 37#64, positionLoad, [⟨false, positionAddr base i, 2⟩]),
   (base + 42#64, degreeLoad, [⟨false, positionAddr base i + 2#64, 2⟩])] ++
    pureEvents copyArgs (base + 48#64)

private theorem index_scale (i : Fin 6) :
    BitVec.ofNat 64 i.val * 4#64 = BitVec.ofNat 64 (4*i.val) := by fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6500000 in
theorem addressing_public {base : Val} {initial s : Cpu} (i : Fin 6)
    (ready : Pointers base initial s i.val) (pc : s.rip = base + 30#64) (live : s.ms = none)
    (finish : (execute addresses s).ms = none) :
    observeOps addresses s = indexEvents base i := by
  let whereTable := {s with regs := s.regs.set .rax (positions base), rip := base + 37#64}
  have delta : 37#64 + BitVec.ofInt 64 (x86PositionsDelta - 37) =
      BitVec.ofInt 64 x86PositionsDelta := by decide +kernel
  have locate : step poolInstruction s = whereTable := by
    simp [poolInstruction, X86.step, Cpu.stopped, live, Cpu.setRip, Cpu.setReg, relative, Ea.addr, Ea.offset,
      positions, whereTable, pc, BitVec.add_assoc, delta]
  have posAddr : (indexOperand 0).addr whereTable (whereTable.rip + 5#64) = positionAddr base i := by
    simp (config := {decide := true}) [indexOperand, Ea.addr, Ea.offset, Scale.toVal, whereTable, positionAddr,
      Regs.get_set_same, Regs.get_set_ne, ready.index, index_scale, BitVec.add_comm]
  let pos := step positionLoad whereTable
  have posEffect := position_load_step whereTable live
  have posPC : pos.rip = base + 42#64 := by rw [show pos = _ from posEffect]; simp [whereTable, BitVec.add_assoc]
  have degAddr : (indexOperand 2).addr pos (pos.rip + 6#64) = positionAddr base i + 2#64 := by
    rw [show pos = _ from posEffect]
    simp (config := {decide := true}) [indexOperand, Ea.addr, Ea.offset, Scale.toVal, whereTable, positionAddr,
      Regs.get_set_same, Regs.get_set_ne, ready.index, index_scale, BitVec.add_assoc, BitVec.add_comm]
  have posLive : pos.ms = none := by rw [show pos = _ from posEffect]; exact live
  let deg := step degreeLoad pos
  have degEffect := degree_load_step pos posLive
  have degPC : deg.rip = base + 48#64 := by rw [show deg = _ from degEffect, posPC, BitVec.add_assoc]; rfl
  have argsLive : (execute copyArgs deg).ms = none := by
    change (execute copyArgs (step degreeLoad (step positionLoad whereTable))).ms = none
    rw [← locate]
    exact finish
  have args := observe_pure copyArgs deg argsLive (by decide +kernel) (by decide +kernel) (by
    intro i h s
    simp only [copyArgs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> rfl)
  have access1 : wrapperAccesses whereTable positionLoad = some [⟨false, positionAddr base i, 2⟩] := by
    change (some [⟨false, (indexOperand 0).addr whereTable (whereTable.rip + 5#64), 2⟩] : Option (List Crypto.ARM64.Imported.DataAccess)) = _
    rw [posAddr]
  have access2 : wrapperAccesses pos degreeLoad = some [⟨false, positionAddr base i + 2#64, 2⟩] := by
    change (some [⟨false, (indexOperand 2).addr pos (pos.rip + 6#64), 2⟩] : Option (List Crypto.ARM64.Imported.DataAccess)) = _
    rw [degAddr]
  change (s.rip, poolInstruction, []) ::
    observeOps (positionLoad :: degreeLoad :: copyArgs) (step poolInstruction s) = _
  rw [locate]
  change _ :: (whereTable.rip, positionLoad, (wrapperAccesses whereTable positionLoad).getD []) ::
    (pos.rip, degreeLoad, (wrapperAccesses pos degreeLoad).getD []) :: observeOps copyArgs deg = _
  rw [access1, access2, args, posPC, degPC, pc]
  rfl

end Crypto.BlsFp12Frobenius.X86_64
