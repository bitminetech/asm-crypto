import Proofs.BlsCoreVerifyPoint.X86Words

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsCoreVerifyPoint.X86_64.Wrapper

open Crypto.BlsCoreVerifyPoint.Image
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

def writeEvents (header : Bool) (pc dest : Val) : List Event :=
  [(pc,⟨.mov .q (.mem (fromReg (if header then .r13 else .r14))) (.imm (writtenValue header)),
    if header then 8 else 7⟩,[⟨true,dest,8⟩])]

theorem write_events (header : Bool) (s : Cpu) :
    observations (writeOp header) s = writeEvents header s.rip (writeDest header s) := by
  cases header <;> simp [writeOp,clear,pairArgs,observations,writeEvents,writeDest,writtenValue,
    Crypto.BlsFpNeg.X86_64.localAccesses,Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    Ea.addr,Ea.offset,fromReg]

theorem write_linked {base : Val} {rights : Authority} (fast header : Bool) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 (writeOffset header))
    (live : s.ms = none) (image : loaded (bytes fast) base s)
    (code : CodeAuthority (bytes fast) base rights)
    (write : ∀ p, DataByte ⟨true, writeDest header s, 8⟩ p → canonical p = true ∧ rights.writable p) :
    LinkedReplay (profileWrapperFamily fast base) rights s
      (writeEvents header s.rip (writeDest header s)) (updated header s) := by
  have grants : DataGrants rights (writeOp header) s := by
    cases header <;>
      simpa [writeOp,writeDest,clear,pairArgs,DataGrants,Crypto.BlsFpNeg.X86_64.localAccesses,
        Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
        Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Ea.addr,Ea.offset,fromReg] using write
  have running : (execute (writeOp header) s).ms = none := by
    rw [write_effect header s live]
    exact live
  obtain ⟨_,path⟩ := wrapper_replay_image (write_checked fast header) pc image code grants running
  have linked := profile_wrapper_linked path
  rw [replay_observes path,write_events,write_effect header s live] at linked
  exact linked

#print axioms write_events
#print axioms write_linked

end Crypto.BlsCoreVerifyPoint.X86_64.Wrapper
