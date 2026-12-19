import Proofs.BlsSign.ARMLaunch
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.ARM64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : Arm64.State} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.BlsSkToPk.ARM64 (secretOut)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.BlsSecretKey.ARM64 (Reads pool)
open Crypto.P256.ModAdd.ARM64 (readLimbs WriteBlock)

structure ParserAccess (s : State) : Prop where
  input : Reads s.mem (s.readReg64 .x0)
  constant : Reads s.mem (pool s)
  literal : readLimbs s.mem (pool s) = modulusWords
  writable : WriteBlock s.mem (s.readReg64 .x1)

structure Parsed (l : Layout) (msg : Input l.child l.msg) (base : Address) (a s : State) : Prop where
  frame : ParsedFrame l msg a s
  pc : s.pc = base + 60#64
  status : s.readReg64 .x0 = if accepted (inputKey l a) then 0#64 else 4#64

theorem Launched.parse (p : Launched l msg base a s) (v : Space l (a.sp) 3136)
    (r : ParserAccess s) :
    Parsed l msg base a (secretOut s) := by
  obtain ⟨pos,result,sp,live,regs,written⟩ := secret_effect s r.input r.constant r.literal r.writable
  rw [p.ptr,p.scalar] at written
  have decoded : Decoded l (a.sp) 3136 96 32 a.mem (frameMem a 96#64) (secretOut s).mem :=
    decode_frame v (by decide) (by decide) p.frame p.saved written
  rw [p.key v,accepted_status] at result
  exact ⟨⟨decoded,sp.trans p.stack,(regs.regs 20 (by decide)).trans p.message,
    (regs.regs 21 (by decide)).trans p.work,(regs.regs 22 (by decide)).trans p.signature,
    live.trans p.live,(regs.regs 18 (by decide)).trans p.platform,regs.vectors.trans p.vectors,
    regs.fpsr.trans p.fpsr,regs.threadPointer.trans p.threadPointer⟩,pos.trans p.link,result⟩

#print axioms Launched.parse

end Crypto.BlsSign.ARM64.Stages
