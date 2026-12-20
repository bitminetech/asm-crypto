import Proofs.KzgFrPow.X86Public
import Proofs.KzgVerifyBlobKzgProofBatch.X86SeedCopy

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 2500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Seed
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Weights (cell Literal Write usable)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open EthLib.Cryptography.Bls (Fr)

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor observes)
open Crypto.Kzg.FrInverse.X86_64 (copyOne copies_one_effect)
open Crypto.Kzg.FrPow.X86_64 (copy_one_public inserted_regs inserted_pc)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)

def events (s : Cpu) := eventsFor ops s
variable {ctx : Context} {r : Region} {n cap : Nat} {s t : Cpu}

theorem Start.run (h : Start ctx r n s) :
    LinkedReplay (Block.family (Calls.bytes ctx.adx ctx.profile) ctx.base) ctx.auth s (events s) (out s) := by
  obtain ⟨_,path,_,obs⟩ := Block.replay_sequence (placed ctx.adx h.profile) h.pc h.entry h.image h.ready
  rw [obs] at path
  exact path

theorem select_trace (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    eventsFor selectOps s = eventsFor selectOps t := by
  simp only [selectOps,eventsFor]
  simp (disch := first | exact ls | exact lt | rfl) only [load_word_effect,step_lea]
  simp (config := {decide := true}) [observes,localAccesses,dataAccesses,operandAccess,loadWord,
    Ea.addr,Ea.offset,fromReg,Size.bytes,pc,sp]

theorem reset_trace (s t : Cpu) (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    eventsFor reset s = eventsFor reset t := by
  simp [reset,eventsFor,observes,localAccesses,dataAccesses,operandAccess,Ea.addr,Ea.offset,
    fromReg,Size.bytes,pc,sp]

theorem split_events (s : Cpu) :
    events s = eventsFor selectOps s ++ publicEvents copyOne (execute selectOps s) ++
      eventsFor reset (execute copyOne (execute selectOps s)) := by rfl

theorem Start.trace (h : Start ctx r n s) (g : Start ctx r n t)
    (stack : PointArgs.sp s = PointArgs.sp t) : events s = events t := by
  obtain ⟨a,b,pc,_,sp,ls⟩ := selected s _ h.pc h.live
  obtain ⟨c,d,pc',_,sp',lt⟩ := selected t _ g.pc g.live
  rw [h.dest] at b
  rw [g.dest] at d
  have one : publicEvents copyOne (execute selectOps s) = publicEvents copyOne (execute selectOps t) :=
    copy_one_public ls lt (pc.trans pc'.symm) (a.trans c.symm) (b.trans d.symm)
  rw [split_events,split_events,select_trace _ _ h.live g.live (h.pc.trans g.pc.symm) stack,
    one,
    copies_one_effect _ ls,copies_one_effect _ lt]
  exact congrArg (List.append _) (reset_trace _ _
    ((inserted_pc _).trans ((congrArg (· + 30#64) (pc.trans pc'.symm)).trans (inserted_pc _).symm))
    ((inserted_regs _ .rsp (by decide)).trans (sp.trans (stack.trans
      (sp'.symm.trans (inserted_regs _ .rsp (by decide)).symm)))))

#print axioms select_trace
#print axioms reset_trace
#print axioms split_events
#print axioms Start.trace
#print axioms Start.run
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Seed
