import Proofs.BlsFastVerify.X86Words

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsFastVerify.X86_64.Wrapper

open Crypto.BlsFastVerify.Image
open Crypto.Baseline (Address)
open X86 Crypto.Baseline
open Crypto.BlsG1Uncompress.X86_64 (DataGrants wrapper_observations_length)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)



open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.X86_64 (DataByte)

def writeEvents (pc dest : Val) : List Event :=
  [(pc,⟨.mov .q (.mem (fromReg (.r14))) (.imm (writtenValue)),
    7⟩,[⟨true,dest,8⟩])]

theorem write_events (s : Cpu) :
    observations (writeOp) s = writeEvents s.rip (writeDest s) := by
  simp [writeOp,clear,observations,writeEvents,writeDest,writtenValue,
    Crypto.BlsFpNeg.X86_64.localAccesses,Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    Ea.addr,Ea.offset,fromReg]

theorem write_linked {base : Val} {rights : Authority} (fast : Bool) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 (writeOffset))
    (live : s.ms = none) (image : loaded (bytes fast) base s)
    (code : CodeAuthority (bytes fast) base rights)
    (write : ∀ p, DataByte ⟨true, writeDest s, 8⟩ p → canonical p = true ∧ rights.writable p) :
    LinkedReplay (profileWrapperFamily fast base) rights s
      (writeEvents s.rip (writeDest s)) (updated s) := by
  have grants : DataGrants rights (writeOp) s := by
    simpa [writeOp,writeDest,clear,DataGrants,Crypto.BlsFpNeg.X86_64.localAccesses,
        Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
        Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Ea.addr,Ea.offset,fromReg] using write
  have running : (execute (writeOp) s).ms = none := by
    rw [write_effect s live]
    exact live
  obtain ⟨_,path⟩ := wrapper_replay_image (write_checked fast) pc image code grants running
  have linked := profile_wrapper_linked path
  rw [replay_observes path,write_events,write_effect s live] at linked
  exact linked

#print axioms write_events
#print axioms write_linked

end Crypto.BlsFastVerify.X86_64.Wrapper
