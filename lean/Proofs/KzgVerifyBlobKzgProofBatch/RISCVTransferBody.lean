import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTransferCode

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 24000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open Crypto.Kzg.VerifyImpl.RISCV64
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.BlsFp12Conjugate (copyWords)

open Crypto.RISCV64 (Addr)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsG1Mul.Standard.RISCV64 (copyPrefix)

def log (c : Piece) (s : CPU) := cycleEvents s (chunk c).words

structure Accesses (ctx : Context) (c : Piece) (s : CPU) : Prop where
  profile : ctx.profile ∈ riscvShaCalls
  pc : s.pc = ctx.base + BitVec.ofNat 64 (body c)
  image : Placed.Installed ctx.profile ctx.base s
  code : CodeGrants (Calls.bytes ctx.profile) ctx.base s
  count : s.reg 7#5 = BitVec.ofNat 64 (chunk c).words
  rights : Grants s (chunk c).words
  source : (⟨s.reg 29#5,8*(chunk c).words⟩ : Region).Valid
  target : (⟨s.reg 30#5,8*(chunk c).words⟩ : Region).Valid
  apart : (⟨s.reg 30#5,8*(chunk c).words⟩ : Region).Disjoint ⟨s.reg 29#5,8*(chunk c).words⟩

variable {ctx : Context} {c : Piece} {s t : CPU}

theorem permitted {events : Events} (path : PointArgs.Path ctx.profile ctx.base s events t)
    (a : Access) (allowed : a.permitted s.mem = true) : a.permitted t.mem = true := by
  induction path with
  | nil => exact allowed
  | @step s t op events fetched grants tail ih => exact ih (op.permitted_after s a allowed)

theorem Accesses.loop (g : Accesses ctx c s) (n : Nat) (bound : n ≤ (chunk c).words) :
    PointArgs.Path ctx.profile ctx.base s (cycleEvents s n) (copyPrefix s n) := by
  induction n with
  | zero => exact .nil s
  | succ n ih =>
    have path := ih (by omega)
    obtain ⟨ready,code⟩ := Placed.keeps_code path g.image g.code
    have h := prefix_facts (chunk c) s g.count n (by omega)
    have here : (copyPrefix s n).pc = ctx.base + BitVec.ofNat 64 (body c) := by
      rw [h.pc,if_pos (by omega),BitVec.add_zero,g.pc]
    obtain ⟨rd,wr⟩ := g.rights n bound
    have data := word_copy_grants (copyPrefix s n) (by rw [h.source];exact permitted (ctx := ctx) path _ rd)
      (by rw [h.dest];exact permitted (ctx := ctx) path _ wr)
    rw [cycleEvents,cycle_effect]
    exact path.append (Placed.fragment_replay (linked c g.profile) here ready code data)

theorem Accesses.run (h : Accesses ctx c s) :
    PointArgs.Path ctx.profile ctx.base s (log c s) (block (chunk c) s) ∧
    Copied (chunk c) s (block (chunk c) s) :=
  ⟨h.loop _ le_rfl,block_effect _ _ h.count h.source h.target h.apart⟩

theorem Accesses.trace (h : Accesses ctx c s) (g : Accesses ctx c t) (_stack : s.reg 2 = t.reg 2)
    (src : s.reg 29#5 = t.reg 29#5) (dst : s.reg 30#5 = t.reg 30#5) :
    log c s = log c t :=
  block_public _ _ _ h.count g.count (h.pc.trans g.pc.symm) src dst _ le_rfl

theorem length (c : Piece) (s : CPU) : (log c s).length ≤ 144 := by
  rw [log,cycle_length]
  cases c <;> decide

#print axioms permitted
#print axioms Accesses.loop
#print axioms Accesses.run
#print axioms Accesses.trace
#print axioms length
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport
