import Proofs.KzgRecoverCellsAndKzgProofs.X86OuterGuard

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors
open Blocks (Context Installed)
open X86
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.ChaCha20.X86_64 (execute)

open FactorCall (Keep)

open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)
open Crypto.Kzg.BatchImages.X86_64 (record rd)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.Kzg.CellChallenge.X86_64 (observes)

def slot (s : Cpu) := s.regs.get .r13 + s.regs.get .rax * 8 + 1581056#64
def found (s : Cpu) := execute (code .load) s

theorem lookup_effect (s : Cpu) (live : s.ms = none) :
    let t := found s
    t.rip = s.rip + 15#64 ∧ Keep s t ∧ t.mem = s.mem ∧
    t.regs.get .rcx = 7#64 ∧ t.regs.get .rsi = 0 ∧ t.regs.get .rax = s.mem.readSize .q (slot s) := by
  simp only [found,code,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_mem _ _ _ (by exact live) rfl,step_xor_reg_reg _ _ _ (by exact live),
    step_mov_reg_imm .d .rcx _ (by exact live)]
  simp (config := {decide := true}) [Keep,slot,
    Value.writeView,Value.trunc,Size.mask,BitVec.add_assoc,
    Ea.addr,Ea.offset,Regs.get_set_ne,Scale.toVal]

theorem lookup_trace (s : Cpu) (live : s.ms = none) :
    rangeEvents (code .load) s =
      record s.rip (code .load) [[rd (slot s)],[],[]] := by
  simp only [code,rangeEvents,record]
  rw [step_mov_reg_mem _ _ _ (by exact live) rfl,step_xor_reg_reg _ _ _ (by exact live)]
  simp (config := {decide := true}) [BitVec.add_assoc,localAccesses,operandAccess,
    dataAccesses,rd,Ea.addr,Ea.offset,Size.bytes,slot,Scale.toVal]

#print axioms lookup_effect
#print axioms lookup_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors
