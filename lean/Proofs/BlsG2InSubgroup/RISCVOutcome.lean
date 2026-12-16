import Proofs.BlsG2InSubgroup.RISCVRequest
import Proofs.BlsG2InSubgroup.RISCVPlatform
import Proofs.BlsG2MulNegX.RISCVSerial
import Proofs.BlsPsi.RISCVEqual
import Proofs.BlsPsi2.RISCVEqual

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

namespace Crypto.BlsG2InSubgroup.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsG2InSubgroupImage
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)

open Crypto.RISCV64 (MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (BorrowAgreement)
open Crypto.RISCV64.Linked (Loaded Replay Scheduled)
open Crypto.Keccak256 (byteLength)

variable {scope : BorrowScope} {p : Addr} {P : Addr → Prop}
  {env : MemorySchedule P} {tick : Nat} {m m' : Machine}
  {s t : CPU} {e f : Trace} {base : Addr}

variable {entry u v a b : CPU} {ctx : Ambient scope} {last : Machine}

open Crypto.BlsG2Double (pointRegion readPoint decode)
open Crypto.BlsG2Mul (Holds Canonical)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset)
open Crypto.BlsG2Mul.Standard.RISCV64 (Suffix)

open Crypto.BlsG1Double.RISCV64 (ReturnFacts)

def bound : Callee → Nat
  | .signed => BlsG2MulNegX.RISCV64.stepsBound
  | .add => BlsG2Add.RISCV64.traceBound
  | .double => BlsG2Double.RISCV64.traceBound
  | .neg => 359
  | .psi => BlsPsi.RISCV64.instructionBound
  | .psi2 => BlsPsi2.RISCV64.instructionBound

def Platform (s t : CPU) := t.reg 3 = s.reg 3 ∧ t.reg 4 = s.reg 4

structure Outcome (k : Callee) (s t : CPU) : Prop where
  caller : ReturnFacts s t
  platform : Platform s t
  value : Value s.mem t.mem (s.reg 10) (s.reg 11) (s.reg 12) k
  frame : ∀ p, ¬(child s k).Contains p → ¬Writes (s.reg 10) (s.reg 11) (s.reg 12) p k →
    t.mem.cells p = s.mem.cells p

structure Start (entry s : CPU) where
  ambient : Ambient (scopeAt entry)
  tick : Nat
  machine : Machine
  actual : CPU
  live : Live (scopeAt entry) machine s actual
  program : Program (scopeAt entry) entry s

def Completed (w : Start entry s) (k : Callee) (e : Trace) :=
  ∃ m' b t, Retired entry w.ambient w.tick w.machine s w.actual e m' t b ∧ Outcome k s t

theorem complete_arithmetic (w : Start entry s) {k : Callee}
    (run : Replay (linkedAt entry) s e t) (rights : Permits (scopeAt entry) e)
    (ret : ReturnFacts s t)
    (value : Value s.mem t.mem (s.reg 10) (s.reg 11) (s.reg 12) k)
    (frame : ∀ p, ¬(child s k).Contains p → ¬Writes (s.reg 10) (s.reg 11) (s.reg 12) p k →
      t.mem.cells p = s.mem.cells p) : Completed w k e := by
  obtain ⟨n,b,h⟩ := arithmetic_retire w.ambient w.tick w.program run rights w.live
  exact ⟨n,b,t,h,ret,⟨replay_platform entry s t run w.program.code _ (.inl rfl),
    replay_platform entry s t run w.program.code _ (.inr rfl)⟩,value,frame⟩

structure Public (k : Callee) (s t : CPU) : Prop where
  pc : s.pc = t.pc
  stack : s.reg 2 = t.reg 2
  link : s.reg 1 = t.reg 1
  x : s.reg 10 = t.reg 10
  y : k ≠ .psi2 → s.reg 11 = t.reg 11
  z : k = .signed ∨ k = .add → s.reg 12 = t.reg 12

theorem public_args {l : Locations} {o : BlsG2InSubgroup.Op}
    (pc : s.pc = t.pc) (stack : s.reg 2 = t.reg 2) (link : s.reg 1 = t.reg 1)
    (x : Args l s o) (y : Args l t o) : Public o.callee s t := by
  cases o <;> simp only [Args,Arguments,Op.callee] at x y ⊢
  all_goals
    refine ⟨pc,stack,link,?_,?_,?_⟩
    all_goals simp_all

theorem Outcome.progress {n : Site} {l : Locations}
    {p : EthLib.Cryptography.Bls.G2} (h : Outcome (op n).callee s t)
    (a : Args l s (op n)) (tr : Tracks l p n.val s.mem)
    (valid : ∀ i, (pointRegion (l i)).Valid)
    (apart : ∀ i j, i ≠ j → (pointRegion (l i)).Disjoint (pointRegion (l j)))
    (space : ∀ i, ((op n).callee = .signed → i ≠ .result) → (pointRegion (l i)).Disjoint (child s (op n).callee)) :
    Tracks l p (n.val+1) t.mem := by
  refine tr.advance valid (Arguments.updated a tr h.value ?_)
  intro i safe notWritten addr here
  refine h.frame addr (fun hf => space i safe addr ⟨here,hf⟩) ?_
  intro written
  obtain ⟨j,yes,there⟩ := Arguments.written a written
  have ne : i ≠ j := by intro bad; subst j; simp [notWritten] at yes
  exact apart i j ne addr ⟨here,there⟩


#print axioms Outcome.progress
end Crypto.BlsG2InSubgroup.RISCV64
