import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVDigestOuter

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.CellChallenge.RISCV64.Qualified

open Crypto.Baseline Crypto.RISCV64.SailPort
open Crypto.RISCV64 (Addr CPU Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.Poly1305.RISCV64 (Op Replay execute loaded)
open Crypto.Kzg.ComputeChallenge (Delegated)
open Crypto.Kzg.ComputeCells.RISCV64 (Readable)
open Crypto.Kzg.Challenge.RISCV64 (restore_replay outer_segment)
open Crypto.BlsFp6Mul.RISCV64 (view)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.HashEntry (guard_scope)

variable {base : Addr} {image : Image} {outer : BorrowScope}

structure EntryContext (c : Enough image base) (outer : BorrowScope) where
  wide : Delegated outer c.scope
  source : CPU
  seen : c.cpu = view c.scope source
  schedule : MemorySchedule outer.protected
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine source
  code : ∀ i < byteLength prefixBytes + 2, c.scope.protected (base + BitVec.ofNat 64 i)
  rom : loaded prefixBytes base source
  place : ChunkCodePlacement prefixBytes base source.mem
  placement : c.body.Placement
  ram : ∀ p, outer.protected p → RAMWindow p 1

variable {c : Enough image base} (env : EntryContext c outer)

def EntryContext.after (seen : guarded c.cpu = view c.scope (guarded env.source)) (m : Machine) (s : CPU) (sys : SystemRegistersAgree env.machine m)
    (state : StateAgrees m s) (eq : BorrowAgreement outer.protected (guarded env.source) s) :
    Ambient c.body outer :=
  ⟨env.wide, guarded env.source, seen,
    env.schedule, c.head.length, s, eq, m, env.board.of_system sys, state, env.placement, env.ram⟩

private theorem serial_eq {a b : CPU} {ops : List Op} {events : List (List Access)}
    (h : Replay prefixBytes base a ops events b) : b = execute ops a := by
  induction h with
  | nil => rfl
  | step _ _ _ ih => exact ih

def EntryContext.Execution (events : List (List Access)) (out : CPU × Machine) : Prop :=
  ∃ (seen : guarded c.cpu = view c.scope (guarded env.source)) (m : Machine) (s : CPU) (sys : SystemRegistersAgree env.machine m)
      (state : StateAgrees m s) (eq : BorrowAgreement outer.protected (guarded env.source) s)
      (tail : List (List Access)),
    ScalarRun env.schedule 0 env.machine env.source c.head m s ∧
    WideExecution (env.after seen m s sys state eq) tail out ∧ events = c.head ++ tail

structure EntryContext.Result (out : CPU × Machine) : Prop where
  value : c.Result (view c.scope out.1)
  state : StateAgrees out.2 out.1
  system : SystemRegistersAgree env.machine out.2
  keeps : ∀ p, outer.protected p → ¬c.scope.exclusive p → out.1.mem.cells p = env.source.mem.cells p
  readable : ∀ p, outer.protected p → Readable out.1.mem env.source.mem p
  writable : ∀ p, outer.exclusive p → env.source.mem.canWrite p 1 = true → out.1.mem.canWrite p 1 = true

theorem EntryContext.execute :
    ∃ out tail, Trace c.body tail ∧ env.Execution (c.head ++ tail) out ∧
      (c.head ++ tail).length ≤ 15 + instructionBound c.args ∧ env.Result out ∧
      ∀ e ∈ c.head ++ tail, ∀ a ∈ e, CallAccess outer (memoryEvent a) := by
  have path : Replay prefixBytes base c.cpu checkOps c.head (guarded c.cpu) := by
    unfold guarded; exact prefix_run c.pc c.code c.grants c.reads
  obtain ⟨restored,serial,seen,_⟩ := restore_replay path env.source env.seen
  have orig : restored = guarded env.source := by unfold guarded; exact serial_eq serial
  subst restored
  have perm := c.permissions
  rw [← guard_scope c] at perm
  have allowed := path.borrowed_accesses perm
  have access := fun e hit a ha => env.wide.widen (allowed e hit a ha)
  obtain ⟨m,s,run,state,sys,eq⟩ := outer_segment serial outer access env.schedule 0
    (BorrowAgreement.refl _ _) env.rom env.place (fun i hi => env.wide.protects _ (env.code i hi))
    env.ram (by decide +kernel) (fun machine i profile wi => guard_sail_decode machine profile i wi)
    env.board env.initial
  obtain ⟨out, tail, trace, ran, bound, res, footprint⟩ := wide_call c.body (env.after seen m s sys state eq)
  refine ⟨out,tail,trace,⟨seen,m,s,sys,state,eq,tail,run,ran,rfl⟩,?_,?_,?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add (Nat.le_of_eq c.toEntry.count) bound
  · obtain ⟨_,_,_,_,_,_,_,_,⟨_,final,system⟩,_⟩ := ran
    have mem : (env.after seen m s sys state eq).source.mem = env.source.mem := (guard_ready env.source).memory
    refine ⟨Enough.result (c := c) res.value,final,sys.trans system,?_,?_,?_⟩
    · rw [← mem]; exact res.keeps
    · rw [← mem]; exact res.readable
    · rw [← mem]; exact res.writable
  · intro e he
    exact (List.mem_append.mp he).elim (access e) (fun h a ha => env.wide.widen (footprint e h a ha))

#print axioms EntryContext.execute
end Crypto.Kzg.CellChallenge.RISCV64.Qualified
