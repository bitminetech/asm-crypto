import Proofs.Secp256k1Sign.X86Calls
import Proofs.Secp256k1Sign.MacRequest
import Proofs.Secp256k1Sign.X86MacCaller
import Proofs.Secp256k1Sign.X86MacSetupReplay
import Proofs.Secp256k1Sign.X86MacReplay

namespace Crypto.Secp256k1.Sign.X86_64
open Crypto.HMACSHA256.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)

set_option maxHeartbeats 3600000
set_option maxRecDepth 26000
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32

def macSystem : SignImage.X86_64.System → Crypto.HMACSHA256.KeyProfile.System
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

theorem mac_resources {fast os authority base} {j : MacIndex} {s t : Cpu} {u : Cpu}
    (set : MacPrepared (macKind j) s t) (call : Entered os (macSite j) base t u)
    (env : MacEnvironment fast (macSystem os) (base + destination os .mac) (s.regs.get .rsp) u authority) :
    MacResources fast (macSystem os) (base + destination os .mac) (s.regs.get .rsp) u authority := by
  refine ⟨env,⟨by rw [call.stack,set.stack],
    ((call.saved .rdx (by decide)).trans set.scratch),
    ((call.saved .rcx (by decide)).trans set.output),env.lower,env.upper⟩,
    ((call.saved .rdi (by decide)).trans set.key),
    ((call.saved .rsi (by decide)).trans set.message),?_,call.live⟩
  rw [call.target,(save_tag_bytes os j).2.2,routineAddress]
  exact (BitVec.add_zero _).symm

theorem mac_invoke {fast os authority base} {j : MacIndex} {s t : Cpu} {u : Cpu}
    (set : MacPrepared (macKind j) s t) (call : Entered os (macSite j) base t u)
    (env : MacEnvironment fast (macSystem os) (base + destination os .mac) (s.regs.get .rsp) u authority)
    {k v tail : ByteArray}
    (req : RequestReady (macKind j) (byteView s.mem) (s.regs.get .rsp) (s.regs.get .rbx) (s.regs.get .rdx) k v tail)
    (safe : ∀ p, ProfileEntryImages fast (macSystem os) (base + destination os .mac) p → ¬ authority.writable p) :
    let c := request (macKind j) (s.regs.get .rbx) k v tail
    let child := base + destination os .mac
    ∃ o, ProfileEntrySerial fast (macSystem os) child authority u c.key c.message 56 200
        (profileEntryScope fast (macSystem os) child u 56 128 200) o ∧
      ProfileEntryResult fast u o c.key c.message 200 ∧
      o.rip = base + BitVec.ofNat 64 (returnOffset j) ∧
      (o.regs.get .rsp) = (s.regs.get .rsp) ∧
      MacOutput (prepareMac (macKind j) (byteView s.mem) (s.regs.get .rsp) (s.regs.get .rbx) (s.regs.get .rdx)) (byteView o.mem) (s.regs.get .rsp) c := by
  have g := mac_resources set call env
  obtain ⟨enc,valid,hk,hm⟩ := req.frame
  have args : MacFrame (byteView u.mem) (s.regs.get .rsp) (request (macKind j) (s.regs.get .rbx) k v tail) := by
    rw [call.memory,byteView_write64,set.stack,set.memory]
    exact enc.push valid env.upper _
  have caller := mac_caller g args hk hm
  obtain ⟨o,run,res,output⟩ := mac_child_execution g.ptr hm caller safe
  refine ⟨o,run,res,?_,?_,?_⟩
  · rw [res.link,call.link,returnOffset,BitVec.ofNat_add,← BitVec.add_assoc]
  · rw [res.stack,g.ptr.stack];bv_omega
  · rw [call.memory,byteView_write64,set.stack,set.memory] at output
    exact output.unpush env.lower

end Crypto.Secp256k1.Sign.X86_64
