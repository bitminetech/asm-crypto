import Proofs.KzgBatchInverse.X86Returned
import Proofs.KzgVerifyBlobKzgProofBatch.PowerProgress

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Multiply
open Crypto.Baseline (Address Region Authority BorrowScope)

open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Crypto.Kzg.FrMul.X86_64
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)
open Weights (cell Write)
open Crypto.ChaCha20.X86_64 (execute)

abbrev Log := List Event
def cost := program.length
def out (s : Cpu) := execute program s

variable {base : Address} {c d : Invocation base} {r : Region} {n i : Nat} {p : Bool}

structure Run (c : Invocation base) (log : Log) : Prop where
  path : Replay base c.authority c.cpu program log (out c.cpu)
  length : log.length = cost
  returned : Crypto.Kzg.BatchInverse.X86_64.ChildReturn c.cpu (out c.cpu)

theorem stored (c : Invocation base) (x y : Fr)
    (left : residue (byteView c.cpu.mem) (leftRegion c.cpu).base = encodeValue x)
    (right : residue (byteView c.cpu.mem) (rightRegion c.cpu).base = encodeValue y)
    (dest : resultRegion c.cpu = cell r n i p)
    (away : (scratchRegion c.cpu).Disjoint r) :
    Write r n i p (byteView c.cpu.mem) (byteView (out c.cpu).mem) (x*y) := by
  have effect := Crypto.Kzg.BatchInverse.X86_64.Multiply.effect c x y left right
  rw [dest] at effect
  refine ⟨?_,effect.result⟩
  intro q hit free
  exact (effect.frame q free).trans
    (Crypto.Kzg.BatchInverse.X86_64.Multiply.stack_effect c q (fun bad => away q ⟨bad,hit⟩))

theorem pair (c d : Invocation base)
    (stack : c.cpu.regs.get .rsp = d.cpu.regs.get .rsp)
    (left : c.cpu.regs.get .rdi = d.cpu.regs.get .rdi)
    (right : c.cpu.regs.get .rsi = d.cpu.regs.get .rsi)
    (dest : c.cpu.regs.get .rdx = d.cpu.regs.get .rdx) :
    ∃ log, Run c log ∧ Run d log := by
  obtain ⟨es,a⟩ := Crypto.Kzg.BatchInverse.X86_64.Multiply.native c
  obtain ⟨fs,b⟩ := Crypto.Kzg.BatchInverse.X86_64.Multiply.native d
  have same : PublicPointers c.cpu d.cpu := ⟨stack,dest,left,right⟩
  have eq := a.observes.trans ((public_trace c.inputs d.inputs same).trans b.observes.symm)
  subst fs
  have len : es.length = cost := a.event_count
  exact ⟨es,⟨a,len,Crypto.Kzg.BatchInverse.X86_64.Multiply.returned c⟩,b,len,Crypto.Kzg.BatchInverse.X86_64.Multiply.returned d⟩

#print axioms stored
#print axioms pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Multiply
