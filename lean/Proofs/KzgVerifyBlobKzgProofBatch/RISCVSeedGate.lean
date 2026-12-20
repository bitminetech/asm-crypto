import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightPair

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 52000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Crypto.RISCV64 (Instruction)
open Crypto.BlsXmd.RISCV64 (br ins lift)
open Crypto.AES128CTR.RISCV64 (Op observations DataGrants runDecoded)
open Crypto.Poly1305.RISCV64 (CodeGrants)

def gate : List Op := [.core (br .eq 23 0 80)]
def branch (s : CPU) := runDecoded gate s
def log (s : CPU) := observations gate s

theorem linked {p : Placement} (profile : p ∈ riscvShaCalls) :
    Placed.checkFragment p 600 gate = true := by
  have all : riscvShaCalls.all (fun q => Placed.checkFragment q 600 gate) = true := by decide +kernel
  exact List.all_eq_true.mp all _ profile

structure Guard (ctx : Context) (n : Nat) (s : CPU) : Prop where
  profile : ctx.profile ∈ riscvShaCalls
  pc : s.pc = ctx.base + 600#64
  count : (s.reg 23).toNat = n
  image : Placed.Installed ctx.profile ctx.base s
  code : CodeGrants (Calls.bytes ctx.profile) ctx.base s

variable {ctx : Context} {n : Nat} {s t : CPU}

theorem Guard.effect (h : Guard ctx n s) :
    branch s = {s with pc := ctx.base + if n = 0 then 680#64 else 604#64} := by
  have zero : s.reg 23 = 0#64 ↔ n = 0 := by rw [← h.count];exact ⟨fun eq => by rw [eq];rfl,fun eq => BitVec.eq_of_toNat_eq eq⟩
  change Crypto.Poly1305.RISCV64.execute [br .eq 23 0 80] s = _
  simp (config := {decide := true}) [Crypto.Poly1305.RISCV64.execute,br,ins,lift,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    Crypto.RISCV64.Branch.taken,CPU.reg,CPU.advance,h.pc,BitVec.add_assoc] at zero ⊢
  split <;> split <;> simp_all

theorem Guard.run (h : Guard ctx n s) :
    PointArgs.Path ctx.profile ctx.base s (log s) (branch s) := by
  apply Placed.fragment_replay (linked h.profile) h.pc h.image h.code
  exact ⟨rfl,trivial⟩

theorem Guard.record (_h : Guard ctx n s) : log s = [[Access.fetch s.pc 4]] := rfl

theorem Guard.trace (h : Guard ctx n s) (g : Guard ctx n t) (_stack : s.reg 2 = t.reg 2) :
    log s = log t := by
  rw [h.record,g.record,h.pc,g.pc]

#print axioms linked
#print axioms Guard.effect
#print axioms Guard.record
#print axioms Guard.run
#print axioms Guard.trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed
