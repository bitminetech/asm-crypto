import Proofs.BlsKeyValidatePoint.X86ParserResult

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

namespace Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages.G1

open Crypto.Baseline (Address Region)
open Crypto.BlsFp12Conjugate (copyWords)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {a s t : Cpu} {base : Val}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)

variable {b : Cpu} {fast : Bool} {auth right : Authority}

open Crypto.BlsG1Uncompress.X86_64 (callerEncoded CallerPublic)

open Crypto.BlsG1Uncompress.X86_64


structure ReturnedTo (s t : Cpu) : Prop where
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  key : t.regs.get .rbx = s.regs.get .rbx
  message : t.regs.get .rbp = s.regs.get .rbp
  signature : t.regs.get .r12 = s.regs.get .r12
  work : t.regs.get .r13 = s.regs.get .r13
  output : t.regs.get .r14 = s.regs.get .r14
  index : t.regs.get .r15 = s.regs.get .r15
  live : t.ms = none

open Crypto.BlsKeyValidatePoint.X86_64 (idle idle_replay)

def restrictParser (rights : Authority) (u : Cpu) : Authority :=
  ⟨rights.readable, fun p => rights.writable p ∧ ((callerFrame u).Contains p ∨ (callerOutput u).Contains p),
    rights.executable⟩

private theorem restricted {adx base rights u} (res : CallerResources adx base rights u) :
    CallerResources adx base (restrictParser rights u) u :=
  { res with writeBorrow := fun p h => ⟨res.writeBorrow p h, h⟩ }

structure ParseRun (fast : Bool) (base : Val) (auth : Authority) (s : Cpu) (e : List Event) (t : Cpu) : Prop where
  run : LinkedReplay (completeFamily fast base) (restrictParser auth s) s e t
  frame : ∀ p, ¬(callerScope fast base s).exclusive p → t.mem.read p = s.mem.read p

structure ParseAnswer (s t : Cpu) : Prop where
  returned : ReturnedTo s t
  status : t.regs.get .rax = BlsG1Uncompress.status (callerEncoded s)
  point : ∀ p, BlsG1Uncompress.reference (callerEncoded s) = some p → callerPoint s t = p

theorem parse_answer (h : CallerResult s t) : ParseAnswer s t := by
  have a := h.abi
  have back : ReturnedTo s t := ⟨a.returnPC,a.stack,a.saved 0,a.saved 1,a.saved 2,a.saved 3,a.saved 4,a.saved 5,a.live⟩
  have value := h.value
  cases eq : BlsG1Uncompress.reference (callerEncoded s) with
  | none =>
    rw [eq] at value
    exact ⟨back,by rw [BlsG1Uncompress.status,eq];exact value.1,fun _ impossible => by rw [eq] at impossible;contradiction⟩
  | some p =>
    rw [eq] at value
    exact ⟨back,by rw [BlsG1Uncompress.status,eq];exact value.1,fun _ same => by rw [eq] at same;exact value.2.trans (Option.some.inj same)⟩

theorem parser_native (x : CallerResources fast base auth a) (y : CallerResources fast base right b)
    (same : CallerPublic a b) :
    ∃ e u v, e.length ≤ instructionBound ∧ ParseRun fast base auth a e u ∧
      ParseRun fast base right b e v ∧ ParseAnswer a u ∧ ParseAnswer b v := by
  obtain ⟨es,u,v,l,r,n⟩ := caller_all_bounded (restricted x) (restricted y) same
    (idle (callerScope fast base a)) (idle (callerScope fast base b))
  have left := idle_replay l.run
  have rightRun := idle_replay r.run
  exact ⟨es,u,v,n,⟨left,fun p no => left.keeps_unwritable p (fun w => no w.2)⟩,
    ⟨rightRun,fun p no => rightRun.keeps_unwritable p (fun w => no w.2)⟩,parse_answer l.result,parse_answer r.result⟩

#print axioms parse_answer
#print axioms parser_native

end Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages.G1
