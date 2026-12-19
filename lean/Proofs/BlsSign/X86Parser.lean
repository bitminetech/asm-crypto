import Proofs.BlsSign.X86Launch
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.X86_64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open X86
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsXmd.X86_64 (rd)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : Cpu} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
variable {auth : Authority}
open Crypto.BlsSkToPk.X86_64 (secretOut)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.BlsSecretKey.X86_64 (poolWords HoldsReturn)

structure ParserAccess (s : Cpu) : Prop where
  literal : poolWords s s.rip = modulusWords
  branch : canonical (s.rip + 0x69#64) = true
  ret : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  link : HoldsReturn s

structure Parsed (l : Layout) (msg : Input l.child l.msg) (base : Address) (a s : Cpu) : Prop where
  frame : ParsedFrame l msg a s
  pc : s.rip = base + 38#64
  status : s.regs.get .rax = if accepted (inputKey l a) then 0#64 else 4#64

theorem Launched.parse (p : Launched l msg fast base a s) (v : Space l (a.regs.get .rsp) 2904)
    (r : ParserAccess s) :
    Parsed l msg base a (secretOut s) := by
  obtain ⟨pos,result,sp,live,m,w,o,written⟩ := secret_effect s p.live r.literal r.branch r.ret r.link
  rw [p.ptr,p.scalar] at written
  have decoded : Decoded l (a.regs.get .rsp) 2904 48 40 (byteView a.mem) (byteView (pushedMemory a 6)) (byteView (secretOut s).mem) :=
    decode_frame v (by decide) (by decide) p.frame p.saved written
  rw [p.key v,accepted_status] at result
  refine ⟨⟨decoded,?_,m.trans p.message,w.trans p.work,o.trans p.signature,live⟩,pos.trans p.link,result⟩
  rw [sp,p.stack]
  bv_omega

#print axioms Launched.parse

end Crypto.BlsSign.X86_64.Stages
