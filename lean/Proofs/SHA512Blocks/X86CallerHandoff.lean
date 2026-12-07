import Models.SHA512CallerRebindImage
import Proofs.SHA512Block.X86Code
import Proofs.Poly1305.X86Init
import Proofs.X86_64.Memory64

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86
open Crypto.SHA512Block.X86_64 (decodeChunk)
open Crypto.SHA512CallerRebindImage.X86_64

private def byteOffset (code : List (Array UInt8)) (i : Nat) : Nat :=
  ((code.take i).map Array.size).sum

theorem entryCallSites :
    byteOffset entry 10 = 26 ∧
    decodeChunk entry[10]! = some ⟨.call (.rel 49#64), 5⟩ ∧
    byteOffset entry 13 = 37 ∧
    decodeChunk entry[13]! = some ⟨.call (.rel 134#64), 5⟩ ∧
    byteOffset entry 16 = 48 ∧
    decodeChunk entry[16]! = some ⟨.call (.rel 443#64), 5⟩ := by
  decide +kernel

theorem updateCallSites :
    byteOffset update 39 = 127 ∧
    decodeChunk update[39]! = some ⟨.call (.rel 476#64), 5⟩ ∧
    byteOffset update 52 = 173 ∧
    decodeChunk update[52]! = some ⟨.call (.rel 430#64), 5⟩ ∧
    byteOffset update 88 = 298 ∧
    decodeChunk update[88]! = some ⟨.call (.rel 305#64), 5⟩ := by
  decide +kernel

theorem finalCallSites :
    byteOffset final 27 = 90 ∧
    decodeChunk final[27]! = some ⟨.call (.rel 193#64), 5⟩ ∧
    byteOffset final 45 = 163 ∧
    decodeChunk final[45]! = some ⟨.call (.rel 120#64), 5⟩ := by
  decide +kernel

def storeCount (src : Operand) : Instr := ⟨.mov .q (.mem {base := some .rsp}) src,
  if src.isMem then 8 else match src with | .imm _ => 8 | _ => 4⟩
def pointCount : Instr := ⟨.mov .q (.reg .rdx) (.reg .rsp), 3⟩

theorem countSlotSites :
    (update.drop 37 |>.take 2).mapM decodeChunk = some [storeCount (.imm 1), pointCount] ∧
    (update.drop 50 |>.take 2).mapM decodeChunk = some [storeCount (.reg .rdx), pointCount] ∧
    (update.drop 86 |>.take 2).mapM decodeChunk = some [storeCount (.imm 1), pointCount] ∧
    (final.drop 25 |>.take 2).mapM decodeChunk = some [storeCount (.imm 1), pointCount] ∧
    (final.drop 43 |>.take 2).mapM decodeChunk = some [storeCount (.imm 1), pointCount] := by
  decide +kernel

private theorem point_writtenCount (s : Cpu) (alive : s.ms = none) :
    step pointCount s = {s with regs := s.regs.set .rdx (s.regs.get .rsp), rip := s.rip + 3#64} := by
  simp [pointCount, step, Cpu.stopped, alive, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView_q, Value.trunc_q]

private theorem count_store (s : Cpu) (src : Operand) (width : Nat) (alive : s.ms = none)
    (wellFormed : wellFormed2 (.mem {base := some .rsp}) src = true)
    (unlocked : (Op.mov .q (.mem {base := some .rsp}) src).lockIllegal = false)
    (v : Val) (value : s.readOperand .q (s.rip + BitVec.ofNat 64 width) src = v) :
    step ⟨.mov .q (.mem {base := some .rsp}) src, width⟩ s =
      { s with
        mem := s.mem.writeSize .q (s.regs.get .rsp) v
        rip := s.rip + BitVec.ofNat 64 width } := by
  rw [Crypto.Poly1305.X86_64.step_mov _ _ _ _ alive wellFormed unlocked, value]
  simp [Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset]

private theorem writtenCount_prepared (s : Cpu) (store : Instr) (v : Val) (alive : s.ms = none)
    (effect : step store s =
      { s with
        mem := s.mem.writeSize .q (s.regs.get .rsp) v
        rip := s.rip + BitVec.ofNat 64 store.len }) :
    let ready := run [store, pointCount] s
    ready.regs.get .rdx = s.regs.get .rsp ∧ ready.mem.readSize .q (ready.regs.get .rdx) = v ∧
      ready.regs.get .rsp = s.regs.get .rsp ∧ ready.ms = none := by
  let after := step store s
  have shape : after = _ := effect
  have nextLive : after.ms = none := (congrArg Cpu.ms shape).trans alive
  have pointed := point_writtenCount after nextLive
  change (step pointCount after).regs.get .rdx = s.regs.get .rsp ∧
    (step pointCount after).mem.readSize .q ((step pointCount after).regs.get .rdx) = v ∧
    (step pointCount after).regs.get .rsp = s.regs.get .rsp ∧ (step pointCount after).ms = none
  rw [pointed, shape]
  simp (config := {decide := true}) [Regs.get_set_ne, alive, Crypto.X86_64.read64_write64]

theorem dynamic_count_prepared (s : Cpu) (alive : s.ms = none) :
    let ready := run [storeCount (.reg .rdx), pointCount] s
    ready.regs.get .rdx = s.regs.get .rsp ∧ ready.mem.readSize .q (ready.regs.get .rdx) = s.regs.get .rdx ∧
      ready.regs.get .rsp = s.regs.get .rsp ∧ ready.ms = none :=
  writtenCount_prepared s _ _ alive
    (count_store s (.reg .rdx) 4 alive (by decide) (by decide) _ (by simp [Cpu.readOperand, Cpu.getReg]))

theorem singleton_count_prepared (s : Cpu) (alive : s.ms = none) :
    let ready := run [storeCount (.imm 1), pointCount] s
    ready.regs.get .rdx = s.regs.get .rsp ∧ ready.mem.readSize .q (ready.regs.get .rdx) = 1#64 ∧
      ready.regs.get .rsp = s.regs.get .rsp ∧ ready.ms = none :=
  writtenCount_prepared s _ _ alive
    (count_store s (.imm 1) 8 alive (by decide) (by decide) _ (by simp [Cpu.readOperand]))

end Crypto.SHA512Blocks.X86_64.Caller
