import Proofs.Secp256k1Sign.ARMMacPair

namespace Crypto.Secp256k1.Sign.ARM64
open Crypto.HMACSHA256.ARM64

set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

private theorem hash_grants {fast base s out message trace}
    (run : FinishSHAExecution fast base s out message trace) :
    GrantsPreserved s.cpu.mem out.cpu.mem := by
  cases fast
  · exact run.1.grants
  · obtain ⟨_,_,observed,_⟩ := run
    exact profile_sha_grants observed

private theorem finish_grants {fast os base s trace out}
    (run : FinishSerialSteps fast os base s trace out) :
    GrantsPreserved s.cpu.mem out.cpu.mem := by
  induction run with
  | localSteps path => exact path.entry_grants
  | sha path => exact hash_grants path
  | append _ _ a b => exact a.trans b

private theorem key_grants {fast os base s key extent authority trace out}
    (run : EntryKeyPath fast os base s key extent authority trace out) :
    GrantsPreserved s.cpu.mem out.cpu.mem := by
  cases run with
  | short _ path => exact path.entry_grants
  | long _ first _ _ _ _ _ _ hash last =>
    exact first.entry_grants.trans ((hash_grants hash).trans last.entry_grants)

theorem mac_preserves_grants {fast os base s key message extent capacity authority scope trace out}
    (run : ProfileEntrySerial fast os base s key message extent capacity authority scope trace out) :
    GrantsPreserved s.cpu.mem out.cpu.mem := by
  cases run with
  | small _ localRun _ => exact localRun.entry_grants
  | full _ enter _ _ _ keyRun _ _ _ _ _ inner _ _ _ _ _ finishRun _ _ tail _ =>
    exact enter.entry_grants.trans ((key_grants keyRun).trans
      (inner.entry_grants.trans ((finish_grants finishRun).trans tail.entry_grants)))

end Crypto.Secp256k1.Sign.ARM64
