import Proofs.KzgExtendedCells.ARMFinish
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.ARM64
open Arm64 (State)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)
open Arm64 (State Reg)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside writeWords_canWrite)
open Crypto.ARM64.Imported (CPUProjection)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_outside_delta canRead_cells_eq canWrite_cells_eq
  canWrite_write64)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.Kzg.Fft (Represents cells)
open Crypto.Kzg.RootsOfUnity (Prefix)
open Crypto.Kzg.BatchInverse (slot)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (ModeledCPUABI nonvolatile)
structure Call (base : Word) where
  cpu : State
  ready : Invocation base cpu
  image : FftImage base cpu

  encoder : EncoderImage base cpu

structure PublicCall {base : Word} (a b : Call base) : Prop where
  stack : a.cpu.sp = b.cpu.sp
  input : a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0
  destination : a.cpu.readReg64 .x1 = b.cpu.readReg64 .x1
  roots : a.cpu.readReg64 .x2 = b.cpu.readReg64 .x2
  outputPtr : a.cpu.readReg64 .x3 = b.cpu.readReg64 .x3
  link : a.cpu.readReg64 .lr = b.cpu.readReg64 .lr

structure Ambient {base : Word} (c : Call base) where
  memory : Environment base c.cpu
  fpcr : BitVec 32

structure Result (base : Word) (s out : State) : Prop where
  returns : out.pc = s.readReg64 .lr
  live : out.status = .Running
  status : out.readReg64 .x0 = 0
  abi : ModeledCPUABI s out
  value : Answer (coeff s) (poly s) (table s) (output s) s.mem out.mem
  frame : ∀ p, (scope base s).protected p → ¬(scope base s).exclusive p → out.mem.cells p = s.mem.cells p

private theorem finish_nonvolatile {base : Word} {s start out : State} {c : Invocation base s}
    {env : Environment base s} {tick : Nat} {obs : List InstructionObservation}
    (finished : FinishRun (state := start) c env tick obs out) (fixed : FixedCPU s out) :
    nonvolatile out = nonvolatile s := by
  funext i
  obtain ⟨i, bound⟩ := i
  interval_cases i
  · exact fixed.x18
  · exact finished.saved ⟨2, by decide⟩
  · exact finished.saved ⟨3, by decide⟩
  · exact finished.saved ⟨4, by decide⟩
  · exact finished.saved ⟨5, by decide⟩
  · exact finished.saved ⟨6, by decide⟩
  · exact finished.saved ⟨7, by decide⟩
  · exact finished.saved ⟨8, by decide⟩
  · exact finished.saved ⟨9, by decide⟩
  · exact finished.saved ⟨10, by decide⟩
  · exact finished.saved ⟨11, by decide⟩
  · exact finished.saved ⟨0, by decide⟩
  · exact finished.saved ⟨1, by decide⟩



def finishBound : Nat := 7

variable {base : Word} {s u out : State} {i tick : Nat} {c : Invocation base s} {env : Environment base s} {es : Trace}

theorem FinishRun.complete (p : Loop base s u 8192)
    (r : FinishRun (state := u) c env tick es out) : Result base s out ∧ es.length ≤ finishBound := by
  have h := p.payload.stable
  have same (q : Word) (hit : (scope base s).protected q) :=
    (r.cells q hit).symm
  have value : Answer (coeff s) (poly s) (table s) (output s) s.mem out.mem := by
    apply result (x := source s) c.canonicalInput.rep
    · apply same_array c.polyValid rfl p.payload.data
      exact fun q hit => (same q (.inr (.inr (.inr (.inl hit)))))
    · apply prefix_cells c.tableValid p.payload.roots
      exact fun q hit => (same q (.inr (.inr (.inl hit))))
    · apply Written.keep c.outputValid rfl p.payload.written
      exact fun q hit => (same q (.inr (.inr (.inr (.inr hit)))))
  have fixed := h.platform.trans r.platform
  refine ⟨⟨r.pc,r.live,r.status.trans (p.done rfl),⟨finish_nonvolatile r fixed,r.stack,
    fixed.vectors,fixed.fpsr,fixed.tls⟩,value,?_⟩,?_⟩
  · intro q hit off
    refine (same q hit).trans ?_
    rcases hit with shared | use
    · obtain ⟨r,l,g⟩ := shared
      exact h.fixed _ l _ g
    · exact False.elim (off use)
  · rw [r.trace];exact le_rfl

end Crypto.Kzg.ExtendedCells.ARM64
