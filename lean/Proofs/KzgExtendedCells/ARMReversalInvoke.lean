import Proofs.KzgExtendedCells.ARMTurn
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Crypto.Kzg.ExtendedCells.ARM64

open Arm64 (State Memory)
open Crypto.Baseline
open Crypto.ARM64.Imported (BorrowEnvironment CPUProjection InstructionObservation SameCellsOn observedAccessEvent
  projection_read64 caller_region_contains_offset codeLoaded_of_cells)
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule Operation PureOperation)
open Crypto.HMACSHA256.ARM64 (savedRegister read64_eq_of_cells)
open Crypto.KzgBitReversal (arena)
open Crypto.KzgBitReversal.ARM64 (inputRegion)

theorem Invocation.reversalCodeListed {base : Word} {s : State} (_ : Invocation base s) :
    Crypto.KzgBitReversal.ARM64.codeRegion (reversalBase base) ∈ fixedRegions base s :=
  List.mem_cons_of_mem _ List.mem_cons_self

theorem Invocation.reversalOrderListed {base : Word} {s : State} (_ : Invocation base s) :
    input base arm64ReversalOrderDelta ∈ fixedRegions base s :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem Invocation.reversalStrideListed {base : Word} {s : State} (_ : Invocation base s) :
    input base arm64ReversalStrideDelta ∈ fixedRegions base s :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

structure ReversalAdmission (base : Word) (initial actual : State) where
  call : Crypto.KzgBitReversal.ARM64.Invocation (reversalBase base)
  cpu : call.cpu = actual
  bits : call.bits = 13
  stride : call.stride = 32
  array : call.array = poly initial
  frame : ∀ p, call.borrow.shared p → (scope base initial).shared p

set_option maxHeartbeats 4000000 in
theorem Turn.admit_reversal {base : Word} {s actual : State} (c : Invocation base s)
    (h : Turn base s actual) : Nonempty (ReversalAdmission base s actual) := by
  have pc := h.pc
  have sp := h.stable.stack
  have destination := h.dest
  have order := h.order
  have stride := h.stride
  have link := h.link
  have running := h.stable.live
  have fixed {r : Region} (listed : r ∈ fixedRegions base s) {p : Word} (hit : r.Contains p) :
      actual.mem.cells p = s.mem.cells p := h.stable.fixed _ listed _ hit
  have fixedWord (delta : Int) (listed : input base delta ∈ fixedRegions base s) :
      actual.mem.read64 (input base delta).base = s.mem.read64 (input base delta).base :=
    read64_eq_of_cells _ (fun i => fixed listed
      (caller_region_contains_offset _ (c.fixedValid _ listed) i.val i.isLt))
  have codeListed := c.reversalCodeListed
  have loaded : (Crypto.KzgBitReversal.ARM64.image (reversalBase base)).CodeLoaded actual.mem := by
    apply codeLoaded_of_cells (c.code .reversal)
    intro i inside
    exact fixed codeListed (caller_region_contains_offset _ (c.fixedValid _ codeListed) i inside)
  have retAlign : (actual.readReg64 .lr).toNat % 4 = 0 := by
    have baseAlign := (Crypto.ARM64.Imported.codeLoaded_iff.mp (c.code .wrapper)).1
    change base.toNat % 4 = 0 at baseAlign
    rw [link, BitVec.toNat_add]
    change (base.toNat + 132) % 2 ^ 64 % 4 = 0
    omega
  have tableEq : arena (actual.readReg64 .x0) 13 32 = poly s := by rw [destination]; rfl
  have constListed (r : Arm64.Reg) (which : r ∈ [Arm64.Reg.x1, Arm64.Reg.x2]) :
      inputRegion (actual.readReg64 r) ∈ fixedRegions base s := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at which
    rcases which with rfl | rfl
    · rw [order]; exact c.reversalOrderListed
    · rw [stride]; exact c.reversalStrideListed
  let call : Crypto.KzgBitReversal.ARM64.Invocation (reversalBase base) := {
    cpu := actual
    pc := pc
    live := running
    imageLoaded := loaded
    codeValid := c.fixedValid _ codeListed
    stackAligned := sp.symm ▸ c.local_aligned
    returnAligned := retAlign
    bits := 13
    bitsPositive := by decide
    bitsFit := by decide
    stride := 32
    multiple := by decide
    inputValid := fun r which => c.fixedValid _ (constListed r which)
    inputAligned := by
      intro r which
      simp only [List.mem_cons, List.not_mem_nil, or_false] at which
      rcases which with rfl | rfl
      · rw [order]; exact c.reversalOrderAlignment
      · rw [stride]; exact c.reversalStrideAlignment
    inputRead := by
      intro r which p hit
      rw [Crypto.ARM64.Imported.canRead_cells_eq actual.mem s.mem p 1 (fun i fit => by
        have zero : i = 0 := by omega
        simpa [zero] using fixed (constListed r which) hit)]
      exact c.fixedRead _ (constListed r which) p hit
    lengthArg := by rw [order]; exact (fixedWord _ c.reversalOrderListed).trans c.reversalOrder
    sizeArg := by rw [stride]; exact (fixedWord _ c.reversalStrideListed).trans c.reversalStride
    extent := tableEq.symm ▸ c.polyValid
    arrayAligned := fun _ => destination.symm ▸ c.polyAligned
    arrayCode := tableEq.symm ▸ c.polyFixed _ codeListed
    arrayInputs := fun r which => tableEq.symm ▸ c.polyFixed _ (constListed r which)
    readable := by
      intro p hit
      rw [tableEq] at hit
      exact h.stable.read _ (.inr (.inr (.inr (.inl hit)))) (c.polyRead p hit)
    writable := by
      intro p hit
      rw [tableEq] at hit
      have same := h.stable.perm _ (.inr (.inr (.inr (.inl hit))))
      simpa only [Memory.canWrite, Memory.allPerm, same] using c.polyWrite p hit
  }
  refine ⟨⟨call, rfl, rfl, rfl, tableEq, ?_⟩⟩
  intro p h
  rcases h with code | orderHit | strideHit
  · exact ⟨_, codeListed, code⟩
  · exact ⟨_, constListed .x1 (by simp), orderHit⟩
  · exact ⟨_, constListed .x2 (by simp), strideHit⟩

end Crypto.Kzg.ExtendedCells.ARM64
