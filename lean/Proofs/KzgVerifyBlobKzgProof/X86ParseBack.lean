import Proofs.KzgVerifyBlobKzgProof.X86ParseCall

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {v : Input} {l : Layout} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : Cpu} {fast : Bool} {auth right child alt : Authority}


open Crypto.Kzg.BlobToPoly.X86_64 (BlobVerifierSite Invocation SamePublic serial_pair SerialResult inputs)

variable (p : Entry l v base fast auth a) (h : Launched l v base fast a s .parse) (site : BlobVerifierSite (Wrapper.target .parse fast base) s child)


open Crypto.Kzg.BlobToPoly.X86_64 (blob_output outputArea stackArea)
open Crypto.HMACSHA256 (stackRegion)

structure AfterParse (l : Layout) (v : Input) (base : Address) (a t : Cpu) : Prop where
  pc : t.rip = base + BitVec.ofNat 64 (Wrapper.returnPC .parse)
  regs : Registers l (stack a) t false
  step : Progress l v a t
  commitment : Commitment l v (memory t)
  result : ParseResult l v (memory t) (t.regs.get .rax)

variable {events : List Event}

theorem parse_regs (run : SerialResult (parseCall p h site) t events) :
    Registers l (stack a) t false := by
  have sp : t.regs.get .rsp = (stack a).body := by
    refine run.stack.trans ?_
    change s.regs.get .rsp + 8#64 = _
    rw [h.sp]
    change (stack a).body - 8#64 + 8#64 = _
    bv_omega
  exact ⟨sp,(run.saved 0).trans h.settings,(run.saved 1).trans h.blob,
    (run.saved 2).trans h.commitment,(run.saved 3).trans h.proof,(run.saved 5).trans h.valid,
    (run.saved 4).trans h.poly,run.live⟩

theorem parse_back (run : SerialResult (parseCall p h site) t events) :
    AfterParse l v base a t := by
  have target : outputArea s 4096 = l.poly := blob_output h.actual.2.2
  have frame : Nested l (stack a) 200 l.poly (memory s) (memory t) := by
    refine ⟨by change 200 ≤ 3752;decide,Crypto.BlsHashToG2Point.X86_64.Stages.byte_retained _ _,?_⟩
    intro x st _ outside
    have eq : stackArea s = stackRegion (stack a).child 200 := by
      unfold stackArea
      rw [h.sp]

    rw [← eq] at st
    rw [← target] at outside
    change some (none,t.mem.read x) = some (none,s.mem.read x)
    rw [run.output.frame x st outside]
    rfl
  obtain ⟨trail,saved,commitment⟩ := frame.parsed p.inputs ⟨p.inputs.valid,h.step.room⟩ h.step.trail h.ready
  exact ⟨run.returned.trans h.link,parse_regs p h site run,⟨h.step.room,trail,h.step.saved.trans saved⟩,
    commitment,run.parsed (parse_inputs p h site) target⟩

#print axioms parse_regs
#print axioms parse_back

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
