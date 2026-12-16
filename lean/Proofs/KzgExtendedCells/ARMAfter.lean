import Proofs.KzgExtendedCells.ARMReversalRun
import Proofs.KzgDomain.Qualified.ARMValue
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

open Crypto.Kzg.Domain.Qualified.ARM64 (permutation_pointwise)
open Crypto.KzgBitReversal (entries address reversed)
open Crypto.Kzg.Fft (Represents cells Reversed)
open Crypto.Kzg.RootsOfUnity (Prefix)
open Crypto.ARM64.Imported (InstructionObservation)

structure Transformed (base : Word) (s u : State) : Prop where
  stable : Stable base s u
  copies : Copies s u
  pc : u.pc = base + 132#64
  roots : Prefix u.mem (table s).base 8192 8192
  data : Represents (cells (poly s) u.mem) (extended (source s))

theorem Turn.transformed {base : Word} {s u out : State} {tick : Nat}
    (c : Invocation base s) (h : Turn base s u)
    {env : Environment base s} {m : BitVec 32} {es : List InstructionObservation}
    (bit : ReversalRun env tick u m es out) :
    Transformed base s out := by
  have data : Represents (cells (poly s) out.mem) (extended (source s)) := by
    apply h.permutation
    funext i j
    let a := bit.admission
    have pointer := (congrArg (·.readReg64 .x0) a.cpu).trans h.dest
    have transport (bits width : Nat) (before after : State) (p : Word)
        (hbits : bits = 13) (hwidth : width = 32)
        (result : Array.ofFn (entries (bits := bits) (stride := width) p after.mem.read8) =
          EthLib.Cryptography.Kzg.BitReversal.bitReversalPermutation
            (Array.ofFn (entries (bits := bits) (stride := width) p before.mem.read8))) :
        Array.ofFn (entries (bits := 13) (stride := 32) p after.mem.read8) =
          EthLib.Cryptography.Kzg.BitReversal.bitReversalPermutation
            (Array.ofFn (entries (bits := 13) (stride := 32) p before.mem.read8)) := by
      subst bits width
      exact result
    have typed := transport a.call.bits a.call.stride a.call.cpu out _
      a.bits a.stride bit.result.result
    rw [pointer, a.cpu] at typed
    have word := permutation_pointwise typed i j
    exact word
  have ps := bit.result.registers
  have st := bit.result.stack
  have loc := bit.result.returns
  rw [bit.admission.cpu] at ps st loc
  have frozen : FixedCPU u out := ⟨ps.regs 18#5 (by decide),ps.vectors,ps.fpsr,ps.threadPointer⟩
  refine ⟨⟨st.trans h.stable.stack,bit.result.live,h.stable.platform.trans frozen,?_,?_,?_,?_⟩,
    ⟨(ps.regs 19#5 (by decide)).trans h.copies.vals,(ps.regs 20#5 (by decide)).trans h.copies.roots,
    (ps.regs 21#5 (by decide)).trans h.copies.dst⟩,loc.trans h.link,?_,data⟩
  · intro p hit
    have f := c.saved_inside p hit
    exact (bit.kept _ (.inr (.inl f)) (fun a => c.stackPoly _ ⟨f,a⟩)).trans (h.stable.saved _ hit)
  · intro r l p hit
    exact (bit.kept _ (.inl ⟨_,l,hit⟩) (fun a => c.polyFixed _ l _ ⟨a,hit⟩)).trans (h.stable.fixed _ l _ hit)
  · exact fun p g ok => bit.read _ g (h.stable.read _ g ok)
  · intro p held
    refine Eq.trans ?_ (h.stable.perm p held)
    by_cases hit : (poly s).Contains p
    · have poly : bit.admission.call.array.Contains p := by rw [bit.admission.array];exact hit
      have same := bit.result.permissions p (.inr poly)
      rw [bit.admission.cpu] at same
      exact same
    · simp only [Arm64.Memory.perm,bit.kept p held hit]
  · apply prefix_cells c.tableValid h.roots
    exact fun p a => bit.kept p (.inr (.inr (.inl a))) (fun b => c.tablePoly _ ⟨a,b⟩)

end Crypto.Kzg.ExtendedCells.ARM64
