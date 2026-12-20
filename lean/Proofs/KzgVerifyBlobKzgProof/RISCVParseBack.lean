import Proofs.KzgVerifyBlobKzgProof.RISCVParseCall
import Proofs.BlsXmd.RISCVReady

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {v : Input} {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : CPU}


open Crypto.Kzg.BlobToPoly.RISCV64 (BlobVerifierSite Invocation SamePublic serial_pair SerialResult inputs)

variable (p : Entry l v base a) (h : Launched l v base a s .parse) (site : BlobVerifierSite (base + BitVec.ofInt 64 (Wrapper.delta .parse)) s)


theorem parse_retained {addr : Addr} {u w : CPU} {e}
    (run : Crypto.Kzg.BlobToPoly.RISCV64.Path addr u e w) : Retained u.mem w.mem := by
  induction run with
  | nil => exact ⟨rfl,fun _ _ h => h⟩
  | cons _ block _ ih =>
    have r := Crypto.BlsXmd.RISCV64.retained_scalar block
    exact ⟨ih.perms.trans (funext r.perm),fun p n h => ih.reads p n (r.read p n h)⟩

open Crypto.Kzg.BlobToPoly.RISCV64 (blob_output outputArea stackArea)
open Crypto.HMACSHA256 (stackRegion)

structure AfterParse (l : Layout) (v : Input) (base : Address) (a t : CPU) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 (Wrapper.returnPC .parse)
  regs : Registers l (stack a) t false
  step : Progress l v a t
  commitment : Commitment l v (memory t)
  result : ParseResult l v (memory t) (t.reg 10#5)

variable {events : List (List Access)}

theorem parse_regs (run : SerialResult (parseCall p h site) t events) :
    Registers l (stack a) t false := by
  have sp : t.reg 2#5 = (stack a).body := by
    exact run.stack.trans (h.sp.trans (BitVec.sub_zero _))
  exact ⟨sp,(run.saved 2).trans h.settings,
    (run.saved 3).trans h.blob,
    (run.saved 4).trans h.commitment,
    (run.saved 5).trans h.proof,
    (run.saved 7).trans h.valid,
    ⟨(run.saved 9).trans h.area,
     (run.saved 8).trans h.poly⟩⟩

theorem parse_back (run : SerialResult (parseCall p h site) t events) :
    AfterParse l v base a t := by
  have target : outputArea s 4096 = l.poly := blob_output h.actual.2.2
  have frame : Nested l (stack a) 336 l.poly (memory s) (memory t) := by
    refine ⟨by change 336 ≤ 4064;decide,parse_retained run.path,?_⟩
    intro x st _ outside
    have eq : stackArea s = stackRegion (stack a).child 336 := by
      unfold stackArea
      rw [h.sp];rfl
    rw [← eq] at st
    rw [← target] at outside
    exact run.output.frame x st outside
  obtain ⟨trail,saved,commitment⟩ := frame.parsed p.inputs ⟨p.inputs.valid,h.step.room⟩ h.step.trail h.ready
  exact ⟨run.returned.trans h.link,parse_regs p h site run,⟨h.step.room,trail,h.step.saved.trans saved,
    ⟨(run.fixed 3#5 (by decide)).trans h.step.fixed.gp,
     (run.fixed 4#5 (by decide)).trans h.step.fixed.tp⟩⟩,
    commitment,run.parsed (parse_inputs p h site) target⟩

#print axioms parse_retained
#print axioms parse_regs
#print axioms parse_back

end Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages
