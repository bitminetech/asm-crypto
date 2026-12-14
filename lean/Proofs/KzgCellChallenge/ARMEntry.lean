import Proofs.KzgCellChallenge.ARMNormalized
import Proofs.KzgCellChallenge.ARMGateTrace
import Proofs.KzgCellChallenge.EthLib

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
namespace Crypto.Kzg.CellChallenge.ARM64.Qualified
open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Mul.ARM64 (view code_view view_scoped)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64 restricted_read8)

structure Entry (base : Word) where
  cpu : State
  args : Inputs
  request : args.Layout
  requestAddress : cpu.readReg64 .x0 = request.base
  encoded : EncodedRequest cpu.mem args request
  bounded : 48 + 48 * args.commitments.size + 2112 * args.entries.size < 2 ^ 61
  extent : Nat
  accessible : (⟨cpu.readReg64 .x1, extent⟩ : Region).Valid
  header : 8 ≤ extent
  headerValue : (cpu.mem.read64 (cpu.readReg64 .x1)).toNat = extent
  pc : cpu.pc = base
  baseAligned : base.toNat % 16 = 0
  running : cpu.status = .Running
  stackAligned : cpu.sp.toNat % 16 = 0
  available : 96 ≤ cpu.sp.toNat
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0

variable {base : Word} {image : Image}

abbrev programs (image : Image) (base : Word) := text image (base + 64#64)

def Entry.need (a : Entry base) := scratchBytes a.args.commitments.size a.args.entries.size

noncomputable def Entry.small (a : Entry base) (sc : BorrowScope) := view sc a.cpu

-- These grants require only the entry image, two public counts, the capacity
-- word and the twelve stack slots touched before either branch can proceed.
structure Front (image : Image) (a : Entry base) (sc : BorrowScope) : Prop where
  loaded : (programs image base .entry).CodeLoaded a.cpu.mem
  codeHeld : ∀ i < (programs image base .entry).code.length,
    sc.protected ((programs image base .entry).base + BitVec.ofNat 64 i)
  grants : EntryGrants (a.small sc)

theorem Entry.threshold (a : Entry base) (sc : BorrowScope) :
    (required (a.small sc)).toNat = a.need := by
  have m : a.cpu.mem.read64 (a.request.base + 0#64) = BitVec.ofNat 64 a.args.commitments.size :=
    a.encoded.header 0
  have n : a.cpu.mem.read64 (a.request.base + 16#64) = BitVec.ofNat 64 a.args.entries.size :=
    a.encoded.header 2
  rw [BitVec.add_zero] at m
  simp only [required, small, view, State.setMem, State.readReg64, restricted_read64]
  change (scratchWord (a.cpu.mem.read64 (a.cpu.readReg64 .x0))
    (a.cpu.mem.read64 (a.cpu.readReg64 .x0 + 16#64))).toNat = _
  rw [a.requestAddress, m, n]
  exact scratch_exact _ _ a.bounded

theorem Entry.capacity (a : Entry base) (sc : BorrowScope) :
    ((a.small sc).mem.read64 ((a.small sc).readReg64 .x1)).toNat = a.extent :=
  (congrArg BitVec.toNat (restricted_read64 sc a.cpu.mem (a.cpu.readReg64 .x1))).trans a.headerValue

theorem Front.linked {a : Entry base} {sc : BorrowScope} (h : Front image a sc) :
    Crypto.ARM64.Linked.LinkedExecution (programs image base) (a.small sc) (initialEvents (a.small sc))
      (checked (a.small sc)) := by
  exact run_gate _ h.grants (by change a.cpu.pc = base + 64#64 - 64#64; rw [a.pc, BitVec.add_sub_cancel])
    a.running (code_view h.loaded h.codeHeld)

theorem Front.next {a : Entry base} {sc : BorrowScope} (h : Front image a sc) :
    (checked (a.small sc)).pc = (if a.need ≤ a.extent then base + 92#64 else base + 84#64) := by
  have pos := (after_check _ h.grants).1
  rw [a.capacity, a.threshold, show (a.small sc).pc = base from a.pc] at pos
  exact pos

structure Public (a b : Entry base) : Prop where
  result : a.cpu.readReg64 .x2 = b.cpu.readReg64 .x2
  request : a.request.base = b.request.base
  scratch : a.cpu.readReg64 .x1 = b.cpu.readReg64 .x1
  extent : a.extent = b.extent
  stack : a.cpu.sp = b.cpu.sp
  link : a.cpu.readReg64 .lr = b.cpu.readReg64 .lr
  commitments : a.args.commitments.size = b.args.commitments.size
  entries : a.args.entries.size = b.args.entries.size
  table : a.request.table = b.request.table
  commitmentIndices : a.request.commitmentIndices = b.request.commitmentIndices
  cellIndices : a.request.cellIndices = b.request.cellIndices
  cells : a.request.cells = b.request.cells
  proofs : a.request.proofs = b.request.proofs
  pointers : a.request.pointers.toList = b.request.pointers.toList

theorem Public.bound {a b : Entry base} (h : Public a b) : a.need = b.need := by
  rw [Entry.need, Entry.need, h.commitments, h.entries]

theorem Public.initial {a b : Entry base} {sa sb : BorrowScope} (h : Public a b)
    (l : Front image a sa) (r : Front image b sb) :
    initialEvents (a.small sa) = initialEvents (b.small sb) := by
  rw [initial_trace _ l.grants, initial_trace _ r.grants, l.next, r.next, h.bound, h.extent,
    show (a.small sa).pc = _ from a.pc, show (b.small sb).pc = _ from b.pc,
    show (a.small sa).sp = (b.small sb).sp from h.stack,
    show (a.small sa).readReg64 .x1 = (b.small sb).readReg64 .x1 from h.scratch,
    show (a.small sa).readReg64 .x0 = (b.small sb).readReg64 .x0 from
      a.requestAddress.trans (h.request.trans b.requestAddress.symm)]

#print axioms Front.linked
#print axioms Public.initial
end Crypto.Kzg.CellChallenge.ARM64.Qualified
