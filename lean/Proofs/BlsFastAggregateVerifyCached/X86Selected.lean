import Proofs.BlsFastAggregateVerifyCached.X86Exit
import Proofs.BlsFastAggregateVerifyCached.X86SelectReplay
import Proofs.BlsFastAggregateVerifyCached.Clear

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

attribute [local irreducible] start checked


private theorem gate_key (s : Cpu) : (afterGate s).regs.get .rdi = s.regs.get .rdi := by
  simp (config := {decide := true}) [afterGate,Regs.get_set_ne]

theorem Entry.arg_key (p : Entry l msg dst base fast auth a) :
    (checked a).regs.get .rdi = l.table.keys := by
  rw [checked,gate_key]
  exact p.capture.key.trans p.regs.key

private theorem gate_indices (s : Cpu) : (afterGate s).regs.get .rsi = s.regs.get .rsi := by
  simp (config := {decide := true}) [afterGate,Regs.get_set_ne]

theorem Entry.arg_indices (p : Entry l msg dst base fast auth a) :
    (checked a).regs.get .rsi = l.table.list.base := by
  rw [checked,gate_indices]
  exact p.capture.indices.trans p.regs.indices

private theorem gate_cache (s : Cpu) : (afterGate s).regs.get .rdx = s.regs.get .rdx := by
  simp (config := {decide := true}) [afterGate,Regs.get_set_ne]

theorem Entry.arg_cache (p : Entry l msg dst base fast auth a) :
    (checked a).regs.get .rdx = l.table.cache.base := by
  rw [checked,gate_cache]
  exact p.capture.cache.trans p.regs.cache

private theorem gate_message (s : Cpu) : (afterGate s).regs.get .rcx = s.regs.get .rcx := by
  simp (config := {decide := true}) [afterGate,Regs.get_set_ne]

theorem Entry.arg_message (p : Entry l msg dst base fast auth a) :
    (checked a).regs.get .rcx = msg.region.base := by
  rw [checked,gate_message]
  exact p.capture.message.trans p.regs.message

private theorem gate_signature (s : Cpu) : (afterGate s).regs.get .r8 = s.regs.get .r8 := by
  simp (config := {decide := true}) [afterGate,Regs.get_set_ne]

theorem Entry.arg_signature (p : Entry l msg dst base fast auth a) :
    (checked a).regs.get .r8 = l.signature := by
  rw [checked,gate_signature]
  exact p.capture.signature.trans p.regs.signature

private theorem gate_work (s : Cpu) : (afterGate s).regs.get .r9 = s.regs.get .r9 := by
  simp (config := {decide := true}) [afterGate,Regs.get_set_ne]

theorem Entry.arg_work (p : Entry l msg dst base fast auth a) :
    (checked a).regs.get .r9 = l.scratch.base := by
  rw [checked,gate_work]
  exact p.capture.work.trans p.regs.work

#print axioms Entry.arg_key
#print axioms Entry.arg_indices
#print axioms Entry.arg_cache
#print axioms Entry.arg_message
#print axioms Entry.arg_signature
#print axioms Entry.arg_work

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
