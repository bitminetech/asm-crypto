import Proofs.BlsCoreVerifyPoint.X86ParserSite

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

namespace Crypto.BlsCoreVerifyPoint.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.X86_64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

open Crypto.BlsG2Uncompress.X86_64 (callerEncoded CallerPublic)

open Crypto.BlsG2Uncompress.X86_64

open Crypto.BlsHashToG2Point.X86_64.Stages (byte_retained)

structure ParseRun (fast : Bool) (base : Val) (auth : Authority) (s : Cpu) (e : List Event) (t : Cpu) : Prop where
  run : LinkedReplay (completedFamily fast base) (callerAuthority fast base s auth) s e t
  frame : ∀ p, ¬(callerScope fast base s).exclusive p → t.mem.read p = s.mem.read p

structure ParseAnswer (s t : Cpu) : Prop where
  returned : ReturnedTo s t
  status : t.regs.get .rax = BlsG2Uncompress.status (callerEncoded s)
  point : ∀ p, BlsG2Uncompress.reference (callerEncoded s) = some p → callerPoint s t = p

theorem parse_answer (h : CallerResult s t) : ParseAnswer s t := by
  have a := h.abi
  have back : ReturnedTo s t := ⟨a.returnPC,a.stack,a.saved 0,a.saved 1,a.saved 2,a.saved 3,a.saved 4,a.live⟩
  have value := h.value
  cases eq : BlsG2Uncompress.reference (callerEncoded s) with
  | none =>
    rw [eq] at value
    exact ⟨back,by rw [BlsG2Uncompress.status,eq];exact value.1,fun _ impossible => by rw [eq] at impossible;contradiction⟩
  | some p =>
    rw [eq] at value
    exact ⟨back,by rw [BlsG2Uncompress.status,eq];exact value.1,fun _ same => by rw [eq] at same;exact value.2.trans (Option.some.inj same)⟩

theorem parser_native (x : CallerResources fast base auth a) (y : CallerResources fast base right b)
    (same : CallerPublic a b) :
    ∃ e u v, e.length ≤ instructionBound fast ∧ ParseRun fast base auth a e u ∧
      ParseRun fast base right b e v ∧ ParseAnswer a u ∧ ParseAnswer b v := by
  obtain ⟨_,_,_,n,l,r⟩ := serial_paired x y same
  exact ⟨_,_,_,n,⟨l.run,fun p no => l.run.keeps_unwritable p (fun w => no w.2)⟩,
    ⟨r.run,fun p no => r.run.keeps_unwritable p (fun w => no w.2)⟩,parse_answer l.result,parse_answer r.result⟩

#print axioms parse_answer
#print axioms parser_native

end Crypto.BlsCoreVerifyPoint.X86_64.Stages
