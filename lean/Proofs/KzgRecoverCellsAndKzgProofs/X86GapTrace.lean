import Proofs.KzgRecoverCellsAndKzgProofs.X86GapLook

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scan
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
    rangeEvents (code .find) s =
      record s.rip (code .find) [[rd (slot s)],[]] := by
  simp only [code,rangeEvents,record]
  simp (config := {decide := true}) [slot,rd,localAccesses,dataAccesses,operandAccess,
    X86.step,Cpu.stopped,live,Cpu.setRip,Cpu.setFlags,Ea.addr,Ea.offset,Size.bytes,
    Scale.toVal]

#print axioms watch
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scan
