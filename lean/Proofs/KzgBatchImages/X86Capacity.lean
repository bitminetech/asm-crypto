import Proofs.KzgBatchImages.WordCapacity
import Proofs.KzgVerifyBlobKzgProofBatch.X86Code
import Proofs.KzgRecoverCellsAndKzgProofs.X86Code
import Proofs.ChaCha20.X86XorControl
import Proofs.Poly1305.X86Emit

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.BatchImages.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg below)
open Crypto.Poly1305.X86_64 (step_add_operand)
open Crypto.Kzg.BatchResult (required)

def scale : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 13), 4⟩

private theorem scaled (s : Cpu) (live : s.ms = none) :
    let t := step scale s
    t.regs = s.regs.set .rax (s.regs.get .rax <<< 13) ∧ t.rip = s.rip + 4#64 ∧
    t.mem = s.mem ∧ t.ms = none := by
  simp (config := {decide := true}) [scale,step,Cpu.stopped,live,
    Cpu.readOperand,Cpu.getReg,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,
    Cpu.setFlags,Cpu.undefBit,Flags.shiftCount,Value.writeView,Value.trunc_q]

def guardOps (blob : Bool) : List Instr :=
  let move : Instr := if blob then ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩
    else ⟨.mov .q (.reg .rax) (.imm 0), 7⟩
  let cmp : Instr := ⟨.bin .cmp .q (.mem (fromReg (if blob then .r14 else .r13) 0)) (.reg .rax),
    if blob then 3 else 4⟩
  [move, scale, ⟨.bin .add .q (.reg .rax) (.imm 2097152), 6⟩, cmp, ⟨.jcc .b (if blob then 2239 else 1295), 6⟩]

theorem guard_image :
    ((KzgVerifyBlobKzgProofBatch.Image.x86Instructions.drop 11).take 5).mapM decodeChunk = some (guardOps true) ∧
    ((KzgVerifyBlobKzgProofBatch.Image.x86ADXInstructions.drop 11).take 5).mapM decodeChunk = some (guardOps true) ∧
    ((KzgRecoverCellsAndKzgProofs.Image.x86Instructions.drop 13).take 5).mapM decodeChunk = some (guardOps false) ∧
    ((KzgRecoverCellsAndKzgProofs.Image.x86ADXInstructions.drop 13).take 5).mapM decodeChunk = some (guardOps false) := by
  decide +kernel

def count (s : Cpu) (blob : Bool) := if blob then s.regs.get .r13 else 0#64
def capacity (s : Cpu) (blob : Bool) := s.mem.readSize .q (s.regs.get (if blob then .r14 else .r13))

private theorem cmp_effect (s : Cpu) (r : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.mem (fromReg r 0)) (.reg .rax), len⟩ s =
      {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.get r)) (s.regs.get .rax) s.flags,
              rip := s.rip + BitVec.ofNat 64 len} := by
  simp [fromReg, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Ea.addr, Ea.offset, Value.trunc_q, Cpu.setFlags, Cpu.setRip, Cpu.readMem]

def sized (s : Cpu) (blob : Bool) :=
  execute ((guardOps blob).take 3) s

theorem sized_effect (s : Cpu) (blob : Bool) (live : s.ms = none) :
    let t := sized s blob
    t.regs = s.regs.set .rax ((count s blob <<< 13) + 2097152#64) ∧
    t.rip = s.rip + (if blob then 13#64 else 17#64) ∧ t.mem = s.mem ∧ t.ms = none := by
  let u := step (if blob then (⟨.mov .q (.reg .rax) (.reg .r13), 3⟩ : Instr)
    else ⟨.mov .q (.reg .rax) (.imm 0), 7⟩) s
  have moved : u = {s with regs := s.regs.set .rax (count s blob), rip := s.rip + (if blob then 3#64 else 7#64)} := by
    cases blob
    · unfold u
      rw [if_neg (by decide), step_mov_reg_imm _ _ _ live]
      rfl
    · unfold u
      rw [if_pos rfl, step_mov_reg_reg _ _ _ live]
      simp [count, Cpu.getReg, Value.writeView, Value.trunc_q]
  obtain ⟨regs, pc, mem, ok⟩ := scaled u (by rw [moved]; exact live)
  have finish : sized s blob = step ⟨.bin .add .q (.reg .rax) (.imm 2097152),6⟩ (step scale u) := rfl
  dsimp only
  rw [finish, step_add_operand _ _ _ _ ok rfl]
  simp only [Cpu.readOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, regs, pc, mem, ok, BitVec.add_assoc]
  cases blob <;> simp [moved, Regs.set_set_same, Poly1305.addWord, live, BitVec.add_assoc] <;> rfl

def compareSize (blob : Bool) : Instr :=
  ⟨.bin .cmp .q (.mem (fromReg (if blob then .r14 else .r13) 0)) (.reg .rax), if blob then 3 else 4⟩
def branch (blob : Bool) : Instr := ⟨.jcc .b (if blob then 2239 else 1295), 6⟩

private theorem finish (s u : Cpu) (blob : Bool) (needed : BitVec 64)
    (target : canonical (s.rip + (if blob then 2261#64 else 1322#64)) = true)
    (regs : u.regs = s.regs.set .rax needed)
    (pc : u.rip = s.rip + (if blob then 13#64 else 17#64)) (mem : u.mem = s.mem) (ok : u.ms = none) :
    let t := step (branch blob) (step (compareSize blob) u)
    t.rip = s.rip + (if (capacity s blob).toNat < needed.toNat
      then (if blob then 2261#64 else 1322#64) else (if blob then 22#64 else 27#64)) ∧
    t.mem = s.mem ∧ t.ms = none := by
  dsimp only [branch, compareSize]
  rw [cmp_effect _ _ _ ok, step_jcc _ _ (by exact ok) (fun _ => by
        rw [pc]; cases blob <;> simp [BitVec.add_assoc] at target ⊢ <;> exact target)]
  simp only [below, regs, mem, pc, ok, BitVec.add_assoc]
  cases blob <;> simp (config := {decide := true}) [capacity, Regs.get_set_ne]
  all_goals split <;> rfl

theorem guard_effect (s : Cpu) (blob : Bool) (live : s.ms = none)
    (fits : BlobCount (count s blob))
    (target : canonical (s.rip + (if blob then 2261#64 else 1322#64)) = true) :
    let t := execute (guardOps blob) s
    t.rip = s.rip + (if (capacity s blob).toNat < required (count s blob).toNat
      then (if blob then 2261#64 else 1322#64) else (if blob then 22#64 else 27#64)) ∧
    t.mem = s.mem ∧ t.ms = none := by
  dsimp only
  obtain ⟨regs,pc,mem,ok⟩ := sized_effect s blob live
  rw [← required_word _ fits]
  exact finish s _ blob _ target regs pc mem ok

#print axioms guard_image
#print axioms guard_effect

end Crypto.Kzg.BatchImages.X86_64
