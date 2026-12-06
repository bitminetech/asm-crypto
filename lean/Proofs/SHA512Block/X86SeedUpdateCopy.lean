import Std.Tactic.BVDecide
import Proofs.SHA512Block.X86SeedWrapperImages
import Proofs.SHA512Block.X86BlockPublicReplay
import Proofs.KzgCellIndices.X86Steps

namespace Crypto.SHA512Block.X86_64

open X86 Crypto.Baseline

def updateCopyLoad : Instr := ⟨.movx .zero .d .b .rax (.mem {base := some .rbp}), 4⟩
def updateCopyStore : Instr := ⟨.mov .b (.mem {base := some .rdi}) (.reg .rax), 2⟩
def updateCopyData : List Instr :=
  [updateCopyLoad, updateCopyStore, ⟨.un .inc .q (.reg .rbp), 3⟩, ⟨.un .inc .q (.reg .rdi), 3⟩,
    ⟨.un .dec .q (.reg .rcx), 3⟩]
def updateCopyJump : Instr := ⟨.jmp (.rel (-22#64)), 2⟩
def updateCopyTest : List Instr :=
  [⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩, ⟨.jcc .e 17#64, 2⟩]

theorem updateCopy_decodes :
    ((Crypto.SHA512SeedImage.X86_64.update.drop 51).take 2).mapM seedDecode = some updateCopyTest ∧
    ((Crypto.SHA512SeedImage.X86_64.update.drop 53).take 6).mapM seedDecode =
      some (updateCopyData ++ [updateCopyJump]) := by decide +kernel

structure UpdateCopyView (s out : Cpu) : Prop where
  memory : out.mem = s.mem.writeSize .b (s.regs.get .rdi) (s.mem.readSize .b (s.regs.get .rbp))
  source : out.regs.get .rbp = s.regs.get .rbp + 1#64
  target : out.regs.get .rdi = s.regs.get .rdi + 1#64
  left : out.regs.get .rcx = s.regs.get .rcx - 1#64
  stack : out.regs.get .rsp = s.regs.get .rsp
  live : out.ms = none
  pc : out.rip = s.rip + 15#64

private theorem load_effect (s : Cpu) (live : s.ms = none) :
    step updateCopyLoad s = {s with
      regs := s.regs.set .rax ((s.mem.read (s.regs.get .rbp)).setWidth 64),
      rip := s.rip + 4#64} := by
  simp [updateCopyLoad, step, Cpu.stopped, live, Cpu.readOperand, Cpu.readMem, Cpu.setReg, Cpu.setRip,
    Ea.addr, Ea.offset, Mem.readSize, Size.bytes, Mem.readN, Value.zext, Value.writeView]
  have lift (v : BitVec 8) : Value.trunc .d (Value.trunc .b (v.setWidth 64)) = v.setWidth 64 := by
    simp [Value.trunc, Size.mask]
    revert v
    decide +kernel
  rw [lift]

private theorem store_effect (s : Cpu) (live : s.ms = none) :
    step updateCopyStore s = {s with
      mem := s.mem.writeSize .b (s.regs.get .rdi) (s.regs.get .rax),
      rip := s.rip + 2#64} := by
  simp [updateCopyStore, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
    Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, Mem.writeSize, Size.bytes, Mem.writeN,
    Value.trunc, Size.mask]
  congr 1
  generalize (s.regs.get .rax).setWidth 8 = octet
  revert octet
  decide +kernel

private theorem bump (s : Cpu) (g : GPR) (live : s.ms = none) :
    step ⟨.un .inc .q (.reg g), 3⟩ s = {s with
      regs := s.regs.set g (s.regs.get g + 1#64),
      rip := s.rip + 3#64, flags := Flags.inc .q (s.regs.get g) s.flags} := by
  simp [step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.writeOperand, Cpu.setReg,
    Cpu.setRip, Value.writeView, Flags.addResult]

private theorem down (s : Cpu) (live : s.ms = none) :
    step ⟨.un .dec .q (.reg .rcx), 3⟩ s = {s with
      regs := s.regs.set .rcx (s.regs.get .rcx - 1#64),
      rip := s.rip + 3#64, flags := Flags.dec .q (s.regs.get .rcx) s.flags} := by
  simp [step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.writeOperand, Cpu.setReg,
    Cpu.setRip, Value.writeView, Flags.subResult]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem updateCopy_effect (s : Cpu) (live : s.ms = none) :
    UpdateCopyView s (run updateCopyData s) := by
  let loaded := step updateCopyLoad s
  let stored := step updateCopyStore loaded
  let source := step ⟨.un .inc .q (.reg .rbp), 3⟩ stored
  let target := step ⟨.un .inc .q (.reg .rdi), 3⟩ source
  have a := load_effect s live
  have b := store_effect loaded (by rw [show loaded = _ from a]; exact live)
  have c := bump stored .rbp (by rw [show stored = _ from b, show loaded = _ from a]; exact live)
  have d := bump source .rdi (by rw [show source = _ from c, show stored = _ from b, show loaded = _ from a]; exact live)
  have e := down target (by
    rw [show target = _ from d, show source = _ from c, show stored = _ from b, show loaded = _ from a]
    exact live)
  have finish : run updateCopyData s = step ⟨.un .dec .q (.reg .rcx), 3⟩ target := rfl
  rw [finish, e, show target = _ from d, show source = _ from c, show stored = _ from b, show loaded = _ from a]
  constructor <;> simp [Regs.get_set_same, Regs.get_set_ne, Mem.readSize, Size.bytes, Mem.readN, BitVec.add_assoc, live]

open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.X86_64 (Event)

private def copyEvents (pc source target : Val) : List Event :=
  [(pc, updateCopyLoad, [⟨false, source, 1⟩]),
    (pc + 4#64, updateCopyStore, [⟨true, target, 1⟩]),
    (pc + 6#64, ⟨.un .inc .q (.reg .rbp), 3⟩, []),
    (pc + 9#64, ⟨.un .inc .q (.reg .rdi), 3⟩, []),
    (pc + 12#64, ⟨.un .dec .q (.reg .rcx), 3⟩, [])]

set_option maxRecDepth 8192 in
theorem updateCopy_observed (s : Cpu) (live : s.ms = none) :
    blockObservation updateCopyData s = copyEvents s.rip (s.regs.get .rbp) (s.regs.get .rdi) := by
  let loaded := step updateCopyLoad s
  let stored := step updateCopyStore loaded
  let source := step ⟨.un .inc .q (.reg .rbp), 3⟩ stored
  have a : loaded = _ := load_effect s live
  have b : stored = _ := store_effect loaded (by rw [a]; exact live)
  have c : source = _ := bump stored .rbp (by rw [b, a]; exact live)
  have d := bump source .rdi (by rw [c, b, a]; exact live)
  change [(_, _, _), (loaded.rip, _, _), (stored.rip, _, _), (source.rip, _, _),
    ((step ⟨.un .inc .q (.reg .rdi), 3⟩ source).rip, _, _)] = _
  rw [d, c, b, a]
  have targetRegs : (step updateCopyLoad s).regs.get .rdi = s.regs.get .rdi := by
    rw [load_effect s live]
    simp [Regs.get_set_ne]
  simp [copyEvents, updateCopyLoad, updateCopyStore, localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, BitVec.add_assoc]
  exact targetRegs

theorem updateCopy_observedMatch {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (source : s.regs.get .rbp = t.regs.get .rbp)
    (target : s.regs.get .rdi = t.regs.get .rdi) :
    blockObservation updateCopyData s = blockObservation updateCopyData t := by
  rw [updateCopy_observed s ls, updateCopy_observed t lt, pc, source, target]

end Crypto.SHA512Block.X86_64
