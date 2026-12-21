import Proofs.KzgFrPow.X86Public
import Proofs.KzgVerifyCellKzgProofBatch.X86PowerCopy

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
open Blocks (Context Installed)
open Crypto.Baseline (Region Address)
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (Progress cell base location free)
open VerifyBlobKzgProofBatch.Weights (Literal)
open EthLib.Cryptography.Bls (Fr)
open X86
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.Kzg.FrInverse.X86_64 (copyOne copies_one_effect insertedLiteral)
open Crypto.Kzg.FrPow.X86_64 (initialized_words inserted_regs inserted_pc inserted_live)

variable {c : Context} {l : Layout} {v : Input} {k : Stack} {s t : Cpu}

open Crypto.Kzg.CellChallenge.X86_64 (eventsFor observes)
open Crypto.Kzg.FrPow.X86_64 (copy_one_public)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.ChaCha20.X86_64 (fromReg)

def seedEvents (s : Cpu) := Native.eventsFor (code .seed) s

theorem Seed.run (h : Seed c l v k s) : Path c s (seedEvents s) (seeded s) :=
  replay (c := c) .seed s h.pc h.image h.rights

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
    seedEvents s = eventsFor selectOps s ++ publicEvents copyOne (execute selectOps s) ++
      eventsFor reset (execute copyOne (execute selectOps s)) := by rfl

theorem Seed.trace (h : Seed c l v k s) (g : Seed c l v k t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) : seedEvents s = seedEvents t := by
  obtain ⟨a,b,pc,_,sp,ls,_⟩ := selected s _ h.pc h.live
  obtain ⟨c,d,pc',_,sp',lt,_⟩ := selected t _ g.pc g.live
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

theorem Seed.paired (h : Seed c l v k s) (g : Seed c l v k t) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ log, Path c s log (seeded s) ∧ Path c t log (seeded t) ∧ log.length = 12 :=
  ⟨_,h.run,(h.trace g sp).symm ▸ g.run,rfl⟩

#print axioms Seed.trace
#print axioms Seed.run
#print axioms Seed.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
