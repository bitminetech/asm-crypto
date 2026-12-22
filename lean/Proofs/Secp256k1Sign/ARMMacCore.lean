import Proofs.Secp256k1Sign.ARMLaunch

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open Crypto.HMACSHA256.ARM64
open Crypto.Baseline (Authority)

attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32

structure MacCore (fast : Bool) (os : SignImage.ARM64.System) (base : BitVec 64) (auth : Authority) (fpcr : BitVec 32) (j : MacIndex) (s : State) (c : Mac)
    (events : List Crypto.ARM64.Imported.InstructionObservation) (o : Crypto.ARM64.CallFrame.State) : Prop where
  front : LaunchAccess os base j s
  child : MacResources fast (macSystem os) (base + destination os .mac) (s.sp) (macEntry os j s) auth
  serial : ProfileEntrySerial fast (macSystem os) (base + destination os .mac)
    (⟨(macEntry os j s),fpcr⟩ : Crypto.ARM64.CallFrame.State) c.key c.message 56 200 auth
    (profileEntryScope fast (macSystem os) (base + destination os .mac) (macEntry os j s) 56 128 200) events o
  fp : o.fpcr = fpcr
  result : ProfileEntryResult fast (macEntry os j s) o.cpu c.key c.message 200
  pc : o.cpu.pc = base + BitVec.ofNat 64 (returnOffset j)
  stack : o.cpu.sp = s.sp
  output : MacOutput (prepareMac (macKind j) s.mem (s.sp) (s.readReg64 .x10) (s.readReg64 .x9))
    o.cpu.mem (s.sp) c
  keyBytes : c.k.size = 32
  messageBytes : c.m.size ≤ 97
  entryCall : ProfileEntryCaller fast (macSystem os) (base + destination os .mac)
    (macEntry os j s) c.key c.message 56 128 200 auth

theorem mac_core {fast os base auth j s} (fpcr : BitVec 32) (h : LaunchAccess os base j s)
    (env : MacEnvironment fast (macSystem os) (base + destination os .mac) (s.sp) (macEntry os j s) auth)
    {k v tail : ByteArray} (req : RequestReady (macKind j) s.mem (s.sp)
      (s.readReg64 .x10) (s.readReg64 .x9) k v tail) :
    ∃ o events, MacCore fast os base auth fpcr j s (request (macKind j) (s.readReg64 .x10) k v tail) events o := by
  have resources := mac_resources (u := (⟨(macEntry os j s),fpcr⟩ : Crypto.ARM64.CallFrame.State)) (j := j) h.setup h.called env h.live
  obtain ⟨o,events,run,res,fp,pc,stack,output⟩ :=
    mac_invoke (u := (⟨(macEntry os j s),fpcr⟩ : Crypto.ARM64.CallFrame.State)) (j := j) h.setup h.called env h.live req
  obtain ⟨enc,_,hk,hm⟩ := req.frame
  have args : MacFrame (macEntry os j s).mem s.sp (request (macKind j) (s.readReg64 .x10) k v tail) := by
    rw [h.called.memory,h.setup.memory]
    exact enc
  exact ⟨o,events,h,resources,run,fp,res,pc,stack,output,hk,hm,mac_caller resources args hk hm⟩

theorem mac_core_public {fast os base auth fpcr other auth' j s t c d xs ys u v}
    (h : MacCore fast os base auth fpcr j s c xs u)
    (g : MacCore fast os base auth' other j t d ys v)
    (same : s.sp = t.sp) (sizes : shape c = shape d) :
    launchEvents os j s ++ xs = launchEvents os j t ++ ys := by
  rw [launch_public h.front g.front same]
  apply congrArg
  exact mac_child_public (s := (⟨(macEntry os j s),fpcr⟩ : Crypto.ARM64.CallFrame.State)) (t := (⟨(macEntry os j t),other⟩ : Crypto.ARM64.CallFrame.State))
    h.child g.child same sizes
    (h.front.called.link.trans g.front.called.link.symm) h.serial g.serial

end Crypto.Secp256k1.Sign.ARM64
