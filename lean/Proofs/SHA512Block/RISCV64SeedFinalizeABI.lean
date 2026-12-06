import Proofs.SHA512Block.RISCV64SeedFinalizeFrameSail

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.Poly1305.RISCV64
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot frameSlot_index)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.Reference.SHA512Block (hashSeed)

structure SeedFinalizeSaved (s : CPU) : Prop where
  returnEven : (s.reg 1#5).toNat % 2 = 0
  slots : ∀ (i : Fin 13) (j : Fin 8),
    let a := savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val
    let opened := seedFinalizeEntered s
    128 ≤ (a - seedBuffer opened).toNat ∧
    64 ≤ (a - opened.reg 10#5).toNat ∧ 64 ≤ (a - opened.reg 11#5).toNat

private theorem slots_outside_compressor (s : CPU) (i : Fin 13) (j : Fin 8) :
    outsideFrame (seedFinalizeEntered s) (savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val) := by
  have calcOffset (base delta : Addr) :
      base + delta - (base - 752#64) = delta + 752#64 := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    calc
      base + delta = delta + base := BitVec.add_comm _ _
      _ = delta + (752#64 + (base - 752#64)) := by rw [BitVec.add_comm 752#64, BitVec.sub_add_cancel]
      _ = (delta + 752#64) + (base - 752#64) := (BitVec.add_assoc _ _ _).symm
  unfold outsideFrame localBase reservedStack
  rw [seedFinalizeEntered_stack, BitVec.add_assoc, calcOffset]
  exact (show ∀ x : Fin 13, ∀ y : Fin 8,
    752 ≤ (wordOffset x.val + BitVec.ofNat 64 y.val + 752#64).toNat by decide +kernel) i j

private theorem seedFinalizeSlot_kept (s : CPU) (seed : Vector UInt8 32)
    (inv : SeedFinalizeInput (seedFinalizeEntered s) seed) (saved : SeedFinalizeSaved s)
    (i : Fin 13) :
    (seedFinalizeBeforeReturn s).mem.read64 (savedBase s + wordOffset i.val) =
      s.reg (frameSlot i.val).register := by
  have status := seedFinalizeStatus_effect (seedFinalBody (seedFinalizeEntered s))
  rw [show (seedFinalizeBeforeReturn s).mem = (seedFinalBody (seedFinalizeEntered s)).mem from status.2.2.1,
    ← caller_enter_saved s 0 i]
  apply read64_eq_of_cells
  intro j
  have h := saved.slots i j
  exact seedFinalBody_outside _ seed inv _ (slots_outside_compressor s i j) h.1 h.2.1 h.2.2

structure SeedFinalizeResult (s out : CPU) (seed : Vector UInt8 32) : Prop where
  result : ∀ i : Fin 64, out.mem.read8 (s.reg 11#5 + BitVec.ofNat 64 i.val) = (hashSeed seed)[i.val].toBitVec
  status : out.reg 10#5 = 0#64
  stack : out.reg 2#5 = s.reg 2#5
  returns : out.pc = s.reg 1#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem seedFinalizeCall_result (s : CPU) (seed : Vector UInt8 32)
    (inv : SeedFinalizeInput (seedFinalizeEntered s) seed) (saved : SeedFinalizeSaved s) :
    SeedFinalizeResult s (seedFinalizeReturned s) seed := by
  let opened := seedFinalizeEntered s
  let before := seedFinalizeBeforeReturn s
  have body := seedFinalBody_reference opened seed inv
  have status := seedFinalizeStatus_effect (seedFinalBody opened)
  have sp : before.reg 2#5 = savedBase s := status.2.1.trans (body.2.1.trans (seedFinalizeEntered_stack s))
  have noStores : (seedFinalizeReturned s).mem = (seedFinalBody opened).mem :=
    (caller_return_memory 0 before).trans status.2.2.1
  refine ⟨?_, (callerLeave_keeps_status before 0).trans status.1, ?_, ?_, ?_⟩
  · intro i
    rw [noStores, ← seedFinalizeEntered_register s 11#5 (by decide)]
    exact body.1 i
  · rw [seedFinalizeReturned, caller_return_stack, sp, savedBase]
    exact BitVec.sub_add_cancel _ _
  · have ra := seedFinalizeSlot_kept s seed inv saved ⟨0, by decide⟩
    rw [seedFinalizeReturned, caller_return_pc, sp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    change before.mem.read64 (savedBase s) &&& ~~~(1#64) = _
    have link : before.mem.read64 (savedBase s) = s.reg 1#5 := by simpa [wordOffset] using ra
    rw [link]
    exact align_link _ saved.returnEven
  · intro i
    have all : frameSlots = (List.range 13).map frameSlot := by decide +kernel
    have present : frameSlot i.val ∈ frameSlots := by
      rw [all]
      exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩
    rw [seedFinalizeReturned, caller_return_slot 0 before _ present, frameSlotAddress, sp,
      savedOffset, frameSlot_index i, Nat.zero_add]
    exact seedFinalizeSlot_kept s seed inv saved i

private theorem finalizedMemory (s : CPU) :
    (seedFinalizeReturned s).mem = (seedFinalBody (seedFinalizeEntered s)).mem :=
  (caller_return_memory 0 (seedFinalizeBeforeReturn s)).trans
    (seedFinalizeStatus_effect (seedFinalBody (seedFinalizeEntered s))).2.2.1

set_option maxRecDepth 8192 in
theorem seedFinalizeCall_outside (s : CPU) (seed : Vector UInt8 32)
    (inv : SeedFinalizeInput (seedFinalizeEntered s) seed) (p : Addr)
    (callee : outsideFrame (seedFinalizeEntered s) p) (frame : 104 ≤ (p - savedBase s).toNat)
    (buffer : 128 ≤ (p - seedBuffer (seedFinalizeEntered s)).toNat)
    (hash : 64 ≤ (p - (seedFinalizeEntered s).reg 10#5).toNat)
    (output : 64 ≤ (p - (seedFinalizeEntered s).reg 11#5).toNat) :
    (seedFinalizeReturned s).mem.cells p = s.mem.cells p := by
  rw [finalizedMemory s, seedFinalBody_outside _ seed inv p callee buffer hash output]
  change (execute (callerEnter 0) s).mem.cells p = _
  rw [(caller_enter_execution s 0).2.2]
  exact writeWords_outside _ _ _ 13 p frame

end Crypto.SHA512Block.RISCV64
