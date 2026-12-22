import Proofs.Secp256k1Sign.ARMCalls
import Proofs.Secp256k1Sign.MacRequest
import Proofs.Secp256k1Sign.ARMMacCaller
import Proofs.Secp256k1Sign.ARMMacSetupReplay
import Proofs.Secp256k1Sign.ARMMacReplay

namespace Crypto.Secp256k1.Sign.ARM64
open Crypto.HMACSHA256.ARM64
open Crypto.ARM64.CallFrame (State)

set_option maxHeartbeats 3600000
set_option maxRecDepth 26000
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32

def macSystem : SignImage.ARM64.System → Crypto.HMACSHA256.KeyProfile.System
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

theorem mac_resources {fast os authority base} {j : MacIndex} {s t : Arm64.State} {u : State}
    (set : MacPrepared (macKind j) s t) (call : Entered os (macSite j) base t u.cpu)
    (env : MacEnvironment fast (macSystem os) (base + destination os .mac) s.sp u.cpu authority) (live : s.status = .Running) :
    MacResources fast (macSystem os) (base + destination os .mac) s.sp u.cpu authority := by
  refine ⟨env,⟨call.stack.trans set.stack,
    ((call.saved 2#5 (by decide)).trans set.scratch),
    ((call.saved 3#5 (by decide)).trans set.output),env.lower,env.upper⟩,
    ((call.saved 0#5 (by decide)).trans set.key),
    ((call.saved 1#5 (by decide)).trans set.message),?_,call.live.trans (set.live.trans live)⟩
  rw [call.target,(save_tag_bytes os j).2.2,routineAddress]
  exact (BitVec.add_zero _).symm

theorem mac_invoke {fast os authority base} {j : MacIndex} {s t : Arm64.State} {u : State}
    (set : MacPrepared (macKind j) s t) (call : Entered os (macSite j) base t u.cpu)
    (env : MacEnvironment fast (macSystem os) (base + destination os .mac) s.sp u.cpu authority) (live : s.status = .Running)
    {k v tail : ByteArray}
    (req : RequestReady (macKind j) s.mem s.sp (s.readReg64 .x10) (s.readReg64 .x9) k v tail) :
    let c := request (macKind j) (s.readReg64 .x10) k v tail
    let child := base + destination os .mac
    ∃ o events, ProfileEntrySerial fast (macSystem os) child u c.key c.message 56 200 authority
        (profileEntryScope fast (macSystem os) child u.cpu 56 128 200) events o ∧
      ProfileEntryResult fast u.cpu o.cpu c.key c.message 200 ∧ o.fpcr = u.fpcr ∧
      o.cpu.pc = base + BitVec.ofNat 64 (returnOffset j) ∧
      o.cpu.sp = s.sp ∧
      MacOutput (prepareMac (macKind j) s.mem s.sp (s.readReg64 .x10) (s.readReg64 .x9)) o.cpu.mem s.sp c := by
  have g := mac_resources set call env live
  obtain ⟨enc,valid,hk,hm⟩ := req.frame
  have args : MacFrame u.cpu.mem s.sp (request (macKind j) (s.readReg64 .x10) k v tail) := by
    rw [call.memory,set.memory]
    exact enc
  have caller := mac_caller g args hk hm
  obtain ⟨o,events,run,res,fpcr,output⟩ := mac_child_execution g.ptr hm caller
  refine ⟨o,events,run,res,fpcr,?_,?_,?_⟩
  · rw [res.link,call.link,returnOffset,BitVec.ofNat_add,← BitVec.add_assoc]
  · exact res.sp.trans g.ptr.stack
  · rw [call.memory,set.memory] at output
    exact output

end Crypto.Secp256k1.Sign.ARM64
