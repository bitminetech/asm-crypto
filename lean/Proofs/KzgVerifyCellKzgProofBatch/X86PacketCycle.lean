import Proofs.KzgVerifyCellKzgProofBatch.X86PacketMoves

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 3400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing
open X86 Crypto.Baseline
open Blocks (Context Installed)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Crypto.ChaCha20.X86_64 (execute accessed)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Sum.VectorCopy (Walk)
open Crypto.Kzg.ShiftVals.X86_64
open private copyPair copy_pair_memory from Proofs.KzgShiftVals.X86Copy

open Crypto.ChaCha20.X86_64 (below)
open Crypto.HMACSHA256.X86_64 (rangeEvents localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)

def wordAt (s : Cpu) (r : GPR) := s.regs.get r + s.regs.get .r9
def turn (s : Cpu) := execute cycle s

def inc : Instr := ⟨.bin .add .q (.reg .r9) (.imm 8),4⟩

private theorem increased (s : Cpu) (live : s.ms = none) :
    X86.step inc s = {s with regs := s.regs.set .r9 (s.regs.get .r9 + 8)
                             flags := Flags.add .q (s.regs.get .r9) 8 s.flags
                             rip := s.rip + 4#64} := by
  simp (config := {decide := true}) [inc,X86.step,Cpu.stopped,live,Cpu.readOperand,
    Cpu.getReg,Value.trunc_q,Cpu.setFlags,Cpu.setRip,Cpu.writeOperand,Cpu.setReg,Value.writeView_q,Flags.addResult]

private theorem data_step (s : Cpu) (live : s.ms = none) :
    execute (cycle.take 3) s =
      let value := s.mem.readSize .q (wordAt s .rsi)
      { s with regs := (s.regs.set .r10 value).set .r9 (s.regs.get .r9 + 8)
               mem := s.mem.writeSize .q (wordAt s .rdi) value
               flags := Flags.add .q (s.regs.get .r9) 8 s.flags
               rip := s.rip + 12#64 } := by
  change X86.step inc (X86.step ⟨.mov .q (.mem (address .rdi)) (.reg .r10),4⟩
    (X86.step ⟨.mov .q (.reg .r10) (.mem (address .rsi)),4⟩ s)) = _
  rw [step_mov_reg_mem _ _ _ live rfl,step_mov_mem_reg _ _ _ (by exact live) rfl,
    increased _ (by exact live)]
  simp (config := {decide := true}) [wordAt,address,Cpu.getReg,Value.trunc_q,
    Value.writeView_q,X86.Scale.toVal,Ea.addr,Ea.offset,Regs.get_set_ne,BitVec.add_assoc]

theorem turn_effect (s : Cpu) (live : s.ms = none) (target : canonical s.rip = true) :
    let t := turn s
    Arrays.Keep s t ∧ t.regs.get .rsi = s.regs.get .rsi ∧ t.regs.get .rdi = s.regs.get .rdi ∧
    t.regs.get .r9 = s.regs.get .r9 + 8#64 ∧
    t.mem = s.mem.writeSize .q (wordAt s .rdi) (s.mem.readSize .q (wordAt s .rsi)) ∧
    t.rip = s.rip + (if (s.regs.get .r9 + 8#64).toNat < 144 then 0#64 else 21#64) := by
  have split : cycle = cycle.take 3 ++
      [⟨.bin .cmp .q (.reg .r9) (.imm 144),7⟩,⟨.jcc .b (-21#64),2⟩] := rfl
  have step := data_step s live
  unfold execute at step
  rw [turn,split,execute,List.foldl_append,step]
  simp only [List.foldl_cons,List.foldl_nil]
  rw [step_cmp_reg_imm _ _ _ (by exact live),step_jcc _ _ (by exact live)
    (fun _ => by simp [BitVec.add_assoc];exact target)]
  simp (config := {decide := true}) [Arrays.Keep,Regs.get_set_ne,Cpu.getReg,Value.trunc_q,
    Value.uval,BitVec.add_assoc]
  clear split step
  split <;> simp_all

theorem turn_trace (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (a : s.regs.get .rsi = t.regs.get .rsi)
    (b : s.regs.get .rdi = t.regs.get .rdi) (k : s.regs.get .r9 = t.regs.get .r9) :
    Native.eventsFor cycle s = Native.eventsFor cycle t := by
  change rangeEvents cycle s = rangeEvents cycle t
  simp (config := {decide := true}) [cycle,rangeEvents,localAccesses,dataAccesses,operandAccess,Ea.addr,
    Ea.offset,Size.bytes,address,Regs.get_set_ne,pc,a,b,k,X86.step,Cpu.stopped,ls,lt,Cpu.setRip,
    Cpu.setFlags,Cpu.writeOperand,Cpu.setReg]

#print axioms turn_effect
#print axioms turn_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing
