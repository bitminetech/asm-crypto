import Proofs.KzgQuotientInDomain.ARMCopyTrace

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)
open Crypto.Kzg.BatchInverse (Stored)

variable {c d : Context} {s t u v : State} {k : Site} {i : Nat} {op : Field} {x y : Fr}
variable {b : Region}

theorem Ready.readable (h : Ready c s) (z : Block c.req c.frame b) : ReadBlock s.mem b.base := by
  have f := caller_region_read s.mem b z.valid (fun p hit => h.read p (z.readable p hit))
  exact ⟨by simpa using f 0 8 (by rw [z.width] <;> decide),f 8 8 (by rw [z.width] <;> decide),
    f 16 8 (by rw [z.width] <;> decide),f 24 8 (by rw [z.width] <;> decide)⟩

theorem Ready.writable (h : Ready c s) (z : Block c.req c.frame b)
    (sub : ∀ p, b.Contains p → c.frame.area.Contains p ∨ c.req.writable p) : WriteBlock s.mem b.base := by
  have f := caller_region_write s.mem b z.valid (fun p hit => h.write p (sub p hit))
  exact ⟨by simpa using f 0 8 (by rw [z.width] <;> decide),f 8 8 (by rw [z.width] <;> decide),
    f 16 8 (by rw [z.width] <;> decide),f 24 8 (by rw [z.width] <;> decide)⟩

def copyEvents (s : State) := decodedEvents copy s

structure Commit (c : Context) (s t : State) (i : Nat) (es : List (InstructionObservation)) : Prop where
  path : c.Path s es t
  result : Stored c.req.dest (view s) (view t) (residue (view s) (acc c.frame).base)
  after : AtIndex c t i (tickAt true)

def copyAt := site .add + 4

theorem Running.read_acc (h : Running c s) : ReadBlock s.mem (s.sp + 32#64) := by
  rw [h.regs.stack]
  exact h.active.ready.readable h.active.ready.layout.accumulator.toBlock

theorem Running.write_dest (h : Running c s) : WriteBlock s.mem (s.readReg64 .x19) := by
  rw [h.regs.dest]
  exact h.active.ready.writable h.active.ready.layout.result.toBlock fun _ hp => .inr (.inr hp)

theorem copied_path (h : AtIndex c s i copyAt) :
    Copied s (runDecoded copy s) ∧ c.Path s (copyEvents s) (runDecoded copy s) := by
  have r := h.running
  have a := r.active.ready
  have l := a.layout

  have read := r.read_acc
  have write := r.write_dest
  have ok := copy_effect s (by rw [r.regs.stack];exact l.accumulator.valid)
    (by rw [r.regs.dest];exact l.result.valid)
    (by rw [r.regs.stack,r.regs.dest];exact (l.locals (a := c.req.dest) (fun _ hp => .inr (.inr hp))).2)
    read write
  exact ⟨ok,segment fragments.copyOK h.pc a.code (ok.live.trans r.live)⟩

theorem commit (h : AtIndex c s i copyAt) : Commit c s (runDecoded copy s) i (copyEvents s) := by
  obtain ⟨ok,path⟩ := copied_path h
  have r := h.running
  have a := r.active
  have result := ok.stored r.regs a.ready.layout
  have active := a.output path result.frame
  have saved : Registers c.entry (runDecoded copy s) :=
    ⟨ok.stack.trans r.regs.stack,
      (ok.stable 19#5 (by decide)).trans r.regs.dest,
      (ok.stable 20#5 (by decide)).trans r.regs.point,
      (ok.stable 21#5 (by decide)).trans r.regs.poly,
      (ok.stable 22#5 (by decide)).trans r.regs.value,
      (ok.stable 23#5 (by decide)).trans r.regs.roots,
      (ok.stable 24#5 (by decide)).trans r.regs.factors,
      (ok.stable 25#5 (by decide)).trans r.regs.inverse⟩
  refine ⟨path,result,⟨⟨active,saved,ok.live.trans r.live,r.mulCode⟩,?_,?_⟩⟩
  · rw [ok.pc,h.pc,BitVec.add_assoc];rfl
  · exact (ok.stable 26#5 (by decide)).trans h.indexEq

theorem commit_pair (h : AtIndex c s i copyAt) (g : AtIndex d t i copyAt) (same : Public c d) :
    ∃ u v es, Commit c s u i es ∧ Commit d t v i es ∧ es.length ≤ 8 := by
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  have sp : s.sp = t.sp :=
    h.running.regs.stack.trans ((congrArg Stack.low same.stack).trans g.running.regs.stack.symm)
  have out : s.readReg64 .x19 = t.readReg64 .x19 :=
    h.running.regs.dest.trans ((congrArg Request.result same.req).trans g.running.regs.dest.symm)
  have e : copyEvents s = copyEvents t := by
    unfold copyEvents
    rw [copy_events s h.running.read_acc h.running.write_dest,
      copy_events t g.running.read_acc g.running.write_dest,pc,sp,out]
  exact ⟨_,_,_,commit h,by rw [e];exact commit g,by
    unfold copyEvents
    rw [copy_events s h.running.read_acc h.running.write_dest]
    exact Nat.le_of_succ_le (Nat.le_of_succ_le (Nat.le_refl 8))⟩

end Crypto.Kzg.QuotientInDomain.ARM64
