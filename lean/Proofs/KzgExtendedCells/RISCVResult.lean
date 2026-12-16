import Proofs.KzgExtendedCells.RISCVFinish
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (Reg reg_put Access memoryEvent)
open Crypto.Kzg.FrInverse.RISCV64 (framed entered_frame_matches)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_outside_delta canRead_cells_eq canWrite_cells_eq
  canWrite_write64)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.Kzg.Fft (Represents cells)
open Crypto.Kzg.RootsOfUnity (Prefix)
open Crypto.Kzg.BatchInverse (slot)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (frameSlot)
structure Call (base : Addr) where
  cpu : CPU
  ready : Invocation base cpu
  image : FftImage base cpu

  encoder : EncoderImage base cpu

structure PublicCall {base : Addr} (a b : Call base) : Prop where
  stack : a.cpu.reg 2#5 = b.cpu.reg 2#5
  input : a.cpu.reg 10#5 = b.cpu.reg 10#5
  destination : a.cpu.reg 11#5 = b.cpu.reg 11#5
  roots : a.cpu.reg 12#5 = b.cpu.reg 12#5
  outputPtr : a.cpu.reg 13#5 = b.cpu.reg 13#5
  link : a.cpu.reg 1#5 = b.cpu.reg 1#5

structure Result (base : Addr) (s out : CPU) : Prop where
  value : Answer (coeff s) (poly s) (table s) (output s) s.mem out.mem
  status : out.reg 10#5 = 0
  link : out.pc = s.reg 1#5
  stack : out.reg 2#5 = s.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  fixedRegisters : ∀ r ∈ ([3#5, 4#5] : List Reg), out.reg r = s.reg r
  unchanged : ∀ p, (scope base s).protected p → ¬(scope base s).exclusive p → out.mem.cells p = s.mem.cells p


def finishBound : Nat := 15

variable {base : Addr} {s u out : CPU} {i tick : Nat} {c : Invocation base s} {env : Environment base s} {es : Trace} {m n : Machine}

theorem FinishRun.complete (p : Loop base s u 8192) (c : Invocation base s)
    (r : FinishRun (s := s) (env := env) (start := tick) (mBit := m) (reversed := u) es n out) : Result base s out ∧ es.length ≤ finishBound := by
  have h := p.payload.stable
  have same (q : Addr) (hit : (scope base s).protected q) :=
    r.cells q hit
  have value : Answer (coeff s) (poly s) (table s) (output s) s.mem out.mem := by
    apply result (x := source s) c.canonicalInput.rep
    · apply same_array c.polyValid rfl p.payload.data
      exact fun q hit => (same q (.inr (.inr (.inr (.inl hit)))))
    · apply prefix_cells c.tableValid p.payload.roots
      exact fun q hit => (same q (.inr (.inr (.inl hit))))
    · apply Written.keep c.outputValid rfl p.payload.written
      exact fun q hit => (same q (.inr (.inr (.inr (.inr hit)))))
  refine ⟨⟨value,r.status,r.link,r.stack,r.saved,?_,?_⟩,?_⟩
  · intro reg member
    refine (r.fixedRegs reg member).trans ?_
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact h.gp
    · exact h.tp
  · intro q hit off
    refine (same q hit).trans ?_
    rcases hit with shared | use
    · exact h.fixed q shared
    · exact False.elim (off use)
  · rw [r.tracePublic];exact le_rfl

end Crypto.Kzg.ExtendedCells.RISCV64
