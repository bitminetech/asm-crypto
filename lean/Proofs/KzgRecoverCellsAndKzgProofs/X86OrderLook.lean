import Proofs.KzgRecoverCellsAndKzgProofs.X86OrderControl
import Proofs.KzgRecoverCellsAndKzgProofs.OrderSteps
import Proofs.BlsXmd.X86Branch

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Ascending
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Installed Path Retained Passed Preserved)
open Crypto.Kzg.RecoverCellsAndKzgProofs.Ascending

open Crypto.X86_64 (byteView byteView_read64 dataAccesses operandAccess)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.Kzg.BatchImages.X86_64 (record rd)
open Crypto.BlsXmd.X86_64 (belowEqual)

def Keep (s t : Cpu) : Prop :=
  bank t = bank s ∧ t.mem = s.mem ∧ t.ms = s.ms

def slot (s : Cpu) := s.regs.get .rbp + (s.regs.get .rcx * 8#64)
def compared (s : Cpu) := execute (code .compare) s
def bad (s : Cpu) := ((byteView s.mem).read64 (slot s)).toNat ≤
  ((byteView s.mem).read64 (slot s - 8#64)).toNat
instance (s : Cpu) : Decidable (bad s) := by unfold bad; infer_instance


theorem effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 1270#64) = true) :
    let t := compared s
    Keep s t ∧ t.regs.get .rcx = s.regs.get .rcx ∧
    t.rip = s.rip + (if bad s then 1270#64 else 16#64) := by
  simp only [compared,code,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_mem _ _ _ (by exact live) rfl]
  let a := s.mem.readSize .q (slot s)
  have cmp : X86.step ⟨.bin .cmp .q (.reg .rax)
      (.mem {base := some .rbp,index := some .rcx,scale := .s8,disp := -8}),5⟩
      {s with regs := s.regs.set .rax a,rip := s.rip + 5#64} =
      {s with regs := s.regs.set .rax a,rip := s.rip + 10#64,flags := Flags.sub .q a (s.mem.readSize .q (slot s - 8#64)) s.flags} := by
    simp (config := {decide := true}) [X86.step,Cpu.stopped,live,Cpu.readOperand,Cpu.readMem,
      Cpu.getReg,Value.trunc_q,Cpu.setFlags,Cpu.setRip,slot,Ea.addr,Ea.offset,Scale.toVal,
      Regs.get_set_ne,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  simp (config := {decide := true}) [Value.writeView_q,Ea.addr,Ea.offset,Scale.toVal]
  erw [cmp]
  rw [step_jcc _ _ (by exact live) (fun _ => by simp only [BitVec.add_assoc];exact target)]
  simp (config := {decide := true}) [Keep,bank,bad,belowEqual,← byteView_read64,a,
    Regs.get_set_ne,BitVec.add_assoc]
  all_goals split <;> rfl

#print axioms effect
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Ascending
