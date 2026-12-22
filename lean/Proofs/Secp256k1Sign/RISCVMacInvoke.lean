import Proofs.Secp256k1Sign.RISCVCalls
import Proofs.Secp256k1Sign.MacRequest
import Proofs.Secp256k1Sign.RISCVMacCaller
import Proofs.Secp256k1Sign.RISCVMacSetupReplay
import Proofs.Secp256k1Sign.RISCVMacReplay

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.HMACSHA256.RISCV64
open Crypto.RISCV64 (CPU)

set_option maxHeartbeats 3600000
set_option maxRecDepth 26000
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32

theorem mac_resources {base} {j : MacIndex} {s t : CPU} {u : CPU}
    (set : MacPrepared (macKind j) s t) (call : Entered (macSite j) base t u)
    (env : MacEnvironment (base + destination .mac) (s.reg 2) u) :
    MacResources (base + destination .mac) (s.reg 2) u := by
  refine ⟨env,⟨(call.saved 2 (by decide)).trans set.stack,
    ((call.saved 12 (by decide)).trans set.scratch),
    ((call.saved 13 (by decide)).trans set.output),env.lower,env.upper⟩,
    ((call.saved 10 (by decide)).trans set.key),
    ((call.saved 11 (by decide)).trans set.message),?_⟩
  rw [call.target,(save_tag_bytes j).2.2,routineAddress]
  exact (BitVec.add_zero _).symm

theorem mac_invoke {base} {j : MacIndex} {s t : CPU} {u : CPU}
    (set : MacPrepared (macKind j) s t) (call : Entered (macSite j) base t u)
    (env : MacEnvironment (base + destination .mac) (s.reg 2) u)
    {k v tail : ByteArray}
    (req : RequestReady (macKind j) s.mem (s.reg 2) (s.reg 6) (s.reg 5) k v tail) :
    let c := request (macKind j) (s.reg 6) k v tail
    let child := base + destination .mac
    ∃ o events, ProgramExecution child u events o ∧
      EntryTrace child u c.key c.message 200 events ∧ PreservesPointers u o ∧
      EntryResult u o 200 (Crypto.Reference.hmacSha256 c.key c.message 200) ∧
      o.pc = base + BitVec.ofNat 64 (returnOffset j) ∧
      (o.reg 2) = (s.reg 2) ∧
      MacOutput (prepareMac (macKind j) s.mem (s.reg 2) (s.reg 6) (s.reg 5)) o.mem (s.reg 2) c := by
  have g := mac_resources set call env
  obtain ⟨enc,valid,hk,hm⟩ := req.frame
  have args : MacFrame u.mem (s.reg 2) (request (macKind j) (s.reg 6) k v tail) := by
    rw [call.memory,set.memory]
    exact enc
  have caller := mac_caller g args hk hm
  obtain ⟨o,events,run,_,trace,ptrs,res,output⟩ := mac_child_execution g.ptr hm caller
  refine ⟨o,events,run,trace,ptrs,res,?_,?_,?_⟩
  · rw [res.2.2.1,returnOffset,BitVec.ofNat_add,← BitVec.add_assoc]
    exact call.link
  · exact res.2.1.trans g.ptr.stack
  · rw [call.memory,set.memory] at output
    exact output

end Crypto.Secp256k1.Sign.RISCV64
