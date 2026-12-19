import Proofs.BlsSign.X86Parser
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
open Crypto.BlsSkToPk.X86_64 (key secretOut)
open Crypto.BlsSkToPk (accepted_iff)

open Crypto.BlsSecretKey.X86_64 (Invocation replay observe_path observations)
open Crypto.X86_64.FieldReplay (Replay)

def parserBase (fast : Bool) (base : Address) := CallSite.secret.target fast base

structure Within (r auth : Authority) : Prop where
  read : ∀ p, r.readable p → auth.readable p
  write : ∀ p, r.writable p → auth.writable p
  exec : ∀ p, r.executable p → auth.executable p

def Installed (fast : Bool) (base : Address) (auth : Authority) (s : Cpu) : Prop :=
  ∃ c : Invocation (parserBase fast base), c.cpu = s ∧ Within c.authority auth

def Native (fast : Bool) (base : Address) (auth : Authority) (s : Cpu) (e : List Event) (t : Cpu) : Prop :=
  ∃ r, Within r auth ∧ Replay BlsSecretKey.X86_64.decodeChunk BlsSecretKey.X86_64.instructions
    (parserBase fast base) r s (BlsSecretKey.X86_64.path (accepted (key s))) e t

def parserEvents (fast : Bool) (base : Address) (l : Layout) (a : Cpu) :=
  observations (parserBase fast base) l.key (a.regs.get .rsp - 88#64)
    (a.regs.get .rsp - 96#64) (accepted (inputKey l a))

theorem Installed.run (v : Space l (a.regs.get .rsp) 2904)
    (p : Launched l msg fast base a s) (r : Installed fast base auth s) :
    Native fast base auth s (parserEvents fast base l a) (secretOut s) ∧
    Parsed l msg base a (secretOut s) := by
  obtain ⟨c,rfl,sub⟩ := r
  have access : ParserAccess c.cpu :=
    ⟨by rw [c.entry];exact c.modulus,c.target,c.returnCanonical,c.keeps_link⟩
  obtain ⟨e,path⟩ := replay c
  have obs := Option.some.inj ((Crypto.BlsSecretKey.X86_64.Replay.observed path).symm.trans (observe_path c))
  change e = observations _ _ _ _ (accepted (key c.cpu)) at obs
  rw [p.ptr,p.scalar,p.stack,p.key v] at obs
  rw [← show e = parserEvents fast base l a from obs]
  exact ⟨⟨_,sub,path⟩,p.parse v access⟩

theorem Native.length {e : List Event} (h : Native fast base auth s e t) : e.length ≤ 28 := by
  obtain ⟨_,_,path⟩ := h
  rw [path.event_count]
  cases accepted (key s) <;> decide +kernel

#print axioms Installed.run
#print axioms Native.length

end Crypto.BlsSign.X86_64.Stages
