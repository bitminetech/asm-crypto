import Proofs.KzgRecoverCellsAndKzgProofs.X86OrderLook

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


theorem watch (s : Cpu) (live : s.ms = none) :
    rangeEvents (code .compare) s =
      record s.rip (code .compare) [[rd (slot s)],[rd (slot s - 8#64)],[]] := by
  simp only [code,rangeEvents,record]
  rw [step_mov_reg_mem _ _ _ (by exact live) rfl]
  simp (config := {decide := true}) [slot,rd,localAccesses,dataAccesses,operandAccess,
    X86.step,Cpu.stopped,live,Cpu.setRip,Cpu.setFlags,Ea.addr,Ea.offset,Size.bytes,
    Regs.get_set_ne,Scale.toVal,BitVec.sub_eq_add_neg,BitVec.add_assoc]

#print axioms watch
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Ascending
