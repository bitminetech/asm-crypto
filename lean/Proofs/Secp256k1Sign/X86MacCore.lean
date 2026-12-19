import Proofs.Secp256k1Sign.X86Launch

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open ECDH.X86_64 (parentTrace DataGrants)
open Crypto.ChaCha20.X86_64 renaming execute → runOps

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open Crypto.HMACSHA256.X86_64
open Crypto.X86_64 (byteView)

attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32

structure MacCore (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (auth : Authority) (j : MacIndex) (s : Cpu) (c : Mac)
    (events : List Crypto.X86_64.Event) (o : Cpu) : Prop where
  front : LaunchAccess os base auth j s
  child : MacResources fast (macSystem os) (base + destination os .mac) (s.regs.get .rsp) (macEntry os j s) auth
  serial : ProfileEntrySerial fast (macSystem os) (base + destination os .mac) auth (macEntry os j s)
    c.key c.message 56 200 (profileEntryScope fast (macSystem os) (base + destination os .mac) (macEntry os j s) 56 128 200) o
  trace : EntryTrace fast (macSystem os) (base + destination os .mac) (macEntry os j s) c.key c.message 56 200 auth events
  result : ProfileEntryResult fast (macEntry os j s) o c.key c.message 200
  pc : o.rip = base + BitVec.ofNat 64 (returnOffset j)
  stack : o.regs.get .rsp = s.regs.get .rsp
  output : MacOutput (prepareMac (macKind j) (byteView s.mem) (s.regs.get .rsp) (s.regs.get .rbx) (s.regs.get .rdx))
    (byteView o.mem) (s.regs.get .rsp) c
  keyBytes : c.k.size = 32
  messageBytes : c.m.size ≤ 97

theorem mac_core {fast os base auth j s} (h : LaunchAccess os base auth j s)
    (env : MacEnvironment fast (macSystem os) (base + destination os .mac) (s.regs.get .rsp) (macEntry os j s) auth)
    {k v tail : ByteArray} (req : RequestReady (macKind j) (byteView s.mem) (s.regs.get .rsp)
      (s.regs.get .rbx) (s.regs.get .rdx) k v tail)
    (safe : ∀ p, ProfileEntryImages fast (macSystem os) (base + destination os .mac) p → ¬ auth.writable p) :
    ∃ o events, MacCore fast os base auth j s (request (macKind j) (s.regs.get .rbx) k v tail) events o := by
  have resources := mac_resources (j := j) h.setup h.called env
  obtain ⟨o,run,res,pc,stack,output⟩ :=
    mac_invoke (j := j) h.setup h.called env req safe
  obtain ⟨events,trace⟩ := serial_trace run
  obtain ⟨_,_,hk,hm⟩ := req.frame
  exact ⟨o,events,h,resources,run,trace,res,pc,stack,output,hk,hm⟩

theorem mac_core_public {fast os base auth auth' j s t c d xs ys u v}
    (h : MacCore fast os base auth j s c xs u)
    (g : MacCore fast os base auth' j t d ys v)
    (same : s.regs.get .rsp = t.regs.get .rsp) (sizes : shape c = shape d) :
    launchEvents os j s ++ xs = launchEvents os j t ++ ys := by
  rw [launch_public h.front g.front same]
  apply congrArg
  exact mac_child_public h.child g.child same sizes
    h.trace g.trace

end Crypto.Secp256k1.Sign.X86_64
