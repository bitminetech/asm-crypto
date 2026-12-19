import Proofs.Secp256k1Sign.RISCVLaunch

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op observations DataGrants)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps

set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

open Crypto.HMACSHA256.RISCV64

attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32

structure MacCore (base : Addr) (j : MacIndex) (s : CPU) (c : Mac)
    (events : List (List Crypto.RISCV64.Access)) (o : CPU) : Prop where
  front : LaunchAccess base j s
  child : MacResources (base + destination .mac) (s.reg 2) (macEntry j s)
  serial : ProgramExecution (base + destination .mac) (macEntry j s) events o
  trace : EntryTrace (base + destination .mac) (macEntry j s) c.key c.message 200 events
  pointers : PreservesPointers (macEntry j s) o
  result : EntryResult (macEntry j s) o 200 (Crypto.Reference.hmacSha256 c.key c.message 200)
  pc : o.pc = base + BitVec.ofNat 64 (returnOffset j)
  stack : o.reg 2 = s.reg 2
  output : MacOutput (prepareMac (macKind j) s.mem (s.reg 2) (s.reg 6) (s.reg 5))
    o.mem (s.reg 2) c
  keyBytes : c.k.size = 32
  messageBytes : c.m.size ≤ 97
  entryCall : EntryCall (base + destination .mac) (macEntry j s) c.key c.message 56 128 200

theorem mac_core {base j s} (h : LaunchAccess base j s)
    (env : MacEnvironment (base + destination .mac) (s.reg 2) (macEntry j s))
    {k v tail : ByteArray} (req : RequestReady (macKind j) s.mem (s.reg 2)
      (s.reg 6) (s.reg 5) k v tail) :
    ∃ o events, MacCore base j s (request (macKind j) (s.reg 6) k v tail) events o := by
  have resources := mac_resources (j := j) h.setup h.called env
  obtain ⟨o,events,run,trace,ptrs,res,pc,stack,output⟩ :=
    mac_invoke (j := j) h.setup h.called env req
  obtain ⟨enc,_,hk,hm⟩ := req.frame
  have args : MacFrame (macEntry j s).mem (s.reg 2) (request (macKind j) (s.reg 6) k v tail) := by
    rw [h.called.memory,h.setup.memory]
    exact enc
  exact ⟨o,events,h,resources,run,trace,ptrs,res,pc,stack,output,hk,hm,mac_caller resources args hk hm⟩

theorem mac_core_public {base j s t c d xs ys u v}
    (h : MacCore base j s c xs u)
    (g : MacCore base j t d ys v)
    (same : s.reg 2 = t.reg 2) (sizes : shape c = shape d) :
    launchEvents j s ++ xs = launchEvents j t ++ ys := by
  rw [launch_public h.front g.front same]
  apply congrArg
  exact mac_child_public h.child g.child same sizes
    (h.front.called.link.trans g.front.called.link.symm) h.trace g.trace

end Crypto.Secp256k1.Sign.RISCV64
