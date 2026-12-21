import Proofs.KzgVerifyCellKzgProofBatch.X86ShiftControl

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Shift
open Blocks (Context Installed)
open X86
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.ChaCha20.X86_64 (execute)

open Table (Prefix)

open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)
open Crypto.Kzg.BatchImages.X86_64 (record rd)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.Kzg.CellChallenge.X86_64 (observes)

def slot (s : Cpu) := s.regs.get .r12 + (s.regs.get .rcx * 8#64)
def found (s : Cpu) := execute (code .lookup) s

theorem lookup_effect (s : Cpu) (live : s.ms = none) :
    let t := found s
    t.rip = s.rip + 4#64 ∧ Arrays.Keep s t ∧ t.mem = s.mem ∧
    t.regs.get .rcx = s.regs.get .rcx ∧ t.regs.get .rsi = s.mem.readSize .q (slot s) := by
  simp only [found,code,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_mem _ _ _ (by exact live) rfl]
  simp (config := {decide := true}) [Arrays.Keep,slot,
    Value.writeView_q,
    Ea.addr,Ea.offset,Regs.get_set_ne,Scale.toVal]

theorem lookup_trace (s : Cpu) :
    Native.eventsFor (code .lookup) s =
      record s.rip (code .lookup) [[rd (slot s)]] := by
  simp only [code,Native.eventsFor,record]
  simp (config := {decide := true}) [Native.data,observes,localAccesses,operandAccess,
    dataAccesses,rd,Ea.addr,Ea.offset,Size.bytes,
    slot,Scale.toVal]

#print axioms lookup_effect
#print axioms lookup_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Shift
