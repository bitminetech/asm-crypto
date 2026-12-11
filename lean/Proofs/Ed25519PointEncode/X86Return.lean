import Proofs.Ed25519PointEncode.X86FinishReplay

namespace Crypto.Ed25519.PointEncode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (savedReg byteView byteView_read64 byteView_write64)
open Crypto.HMACSHA256.ARM64 (writeWords_outside read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open Crypto.Ed25519.PublicKey.X86_64 (fragment_keepsText)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside)
open Crypto.HMACSHA256.X86_64 (restoredState restored_stack_and_link restored_register restored_status restored_live)
open Crypto.Poly1305.X86_64 (caller_leave_execution DataGrants Replay fragment_replay)
open Crypto.HMACSHA256.X86_64 (returnCode returnSlots releaseFrame release_step)
open Crypto.Ed25519.FePow.X86_64 (pops_granted)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.Ed25519.PublicKey (setSignBit)

def returned (s : Cpu) : Cpu := run encodeRestore s

structure ReturnTail {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  pc : s.rip = base + 146#64
  text : loaded encodeImage base s
  live : s.ms = none
  stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 152#64
  status : s.regs.get .rax = 0#64
  link : s.mem.readSize .q (c.cpu.regs.get .rsp) = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  saved : ∀ i : Fin 6, s.mem.readSize .q
    (c.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * (5 - i.val))) = c.cpu.regs.get (savedReg i)

structure ReturnBoundary (initial input out : Cpu) : Prop where
  pc : out.rip = initial.mem.readSize .q (initial.regs.get .rsp)
  live : out.ms = none
  stack : out.regs.get .rsp = initial.regs.get .rsp + 8#64
  status : out.regs.get .rax = 0#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = initial.regs.get (savedReg i)
  memory : out.mem = input.mem

attribute [local irreducible] restoredState

theorem ReturnTail.effect {base : Val} {c : Invocation base} {s : Cpu} (tail : ReturnTail c s) :
    ReturnBoundary c.cpu s (returned s) := by
  have link : s.regs.get .rsp + 104#64 + 48#64 = c.cpu.regs.get .rsp := by rw [tail.stack]; bv_omega
  have saved : s.regs.get .rsp + 104#64 = c.cpu.regs.get .rsp - 48#64 := by rw [tail.stack]; bv_omega
  have canonicalLink : canonical (s.mem.readSize .q (s.regs.get .rsp + 104#64 + 48#64)) = true := by
    rw [link, tail.link]
    exact c.returnPC
  have endState : returned s = restoredState s 104#64 4 :=
    caller_leave_execution _ _ _ tail.live canonicalLink
  rw [endState]
  obtain ⟨stack, pc, memory⟩ := restored_stack_and_link s 104#64 4
  refine ⟨pc.trans (by rw [link, tail.link]), (restored_live _ _ _).trans tail.live,
    stack.trans (by rw [tail.stack]; bv_omega), (restored_status _ _ _).trans tail.status, ?_, memory⟩
  intro i
  rw [restored_register, saved]
  exact tail.saved i

private theorem ReturnTail.grants {base : Val} {c : Invocation base} {s : Cpu} (tail : ReturnTail c s) :
    DataGrants c.auth encodeRestore s := by
  unfold encodeRestore returnCode
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  rw [release_step _ _ _ tail.live]
  refine pops_granted returnSlots c.auth _ (by exact tail.live) (by decide +kernel) ?_
  intro i size p hit
  obtain ⟨j, small, rfl⟩ := hit
  change i < 7 at size
  change j < 8 at small
  have start : (releaseFrame s 104#64 4).regs.get .rsp = c.cpu.regs.get .rsp - 48#64 := by
    rw [releaseFrame, Regs.get_set_same, tail.stack]
    bv_omega
  let p := (releaseFrame s 104#64 4).regs.get .rsp + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j
  change canonical p = true ∧ c.auth.readable p
  dsimp only [p]
  rw [start]
  by_cases link : i = 6
  · subst i
    let p := c.cpu.regs.get .rsp - 48#64 + 48#64 + BitVec.ofNat 64 j
    change canonical p = true ∧ c.auth.readable p
    dsimp only [p]
    rw [BitVec.sub_add_cancel]
    have here := caller_region_contains_offset _ c.returnFits j small
    have shared : readFootprint base c.cpu ((returnRegion c.cpu).base + BitVec.ofNat 64 j) :=
      .inr (.inr (.inr (.inr (.inr (.inl here)))))
    exact ⟨c.addresses _ (.inl shared), c.returnRead _ here⟩
  · have addr : c.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j =
        (stackRegion c.cpu).base + BitVec.ofNat 64 (344 + 8 * i + j) := by
      unfold stackRegion
      rw [BitVec.ofNat_add, BitVec.ofNat_add]
      bv_omega
    rw [addr]
    have here := caller_region_contains_offset _ c.stackValid (344 + 8 * i + j) (by
      change 344 + 8 * i + j < 392
      omega)
    exact ⟨c.addresses _ (.inr (.inl here)), c.stackRead _ here⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2400000 in
theorem ReturnTail.path {base : Val} {c : Invocation base} {s : Cpu} (tail : ReturnTail c s) :
    ∃ events, Replay encodeImage base c.auth s encodeRestore events (returned s) := by
  have live : (returned s).ms = none := tail.effect.live
  exact fragment_replay (off := 146) (ops := encodeRestore) (by decide +kernel)
    tail.pc tail.text c.encodingCode tail.grants live

theorem FinishTail.outside {base : Val} {c : Invocation base} {s : Cpu} (h : FinishTail c s)
    (p : Val) (apart : ¬ (outputRegion c.cpu).Contains p) :
    (byteView (encodedPointStored s).mem).cells p = (byteView s.mem).cells p := by
  let target := outputRegion c.cpu
  have fit : 24 + 8 ≤ target.bytes := by change 32 ≤ 32; exact Nat.le_refl _
  let hi := slice target 24 8
  have dst : s.regs.get .rbx + 24#64 = hi.base := by rw [h.destination]; rfl
  rw [finishMemory s h.memoryAccess]
  rw [h.destination, writeWords_outside _ _ _ _ _ (by
    have gap := caller_outside_delta target c.outputFits p apart
    change 32 ≤ _ at gap
    exact Nat.le_trans (by decide : 24 ≤ 32) gap), byteView_write64]
  apply write64_cells_outside
  change 8 ≤ (p - ((outputRegion c.cpu).base + 24#64)).toNat
  rw [show (outputRegion c.cpu).base + 24#64 = hi.base from rfl]
  exact caller_outside_delta hi (slice_valid c.outputFits fit (by decide)) p (fun hit =>
    apart (slice_inside c.outputFits fit (by decide) p hit))

theorem FinishTail.returnTail {base : Val} {c : Invocation base} {s : Cpu} (h : FinishTail c s)
    (link : s.mem.readSize .q (c.cpu.regs.get .rsp) = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp))
    (saved : ∀ i : Fin 6, s.mem.readSize .q
      (c.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * (5 - i.val))) = c.cpu.regs.get (savedReg i)) :
    ReturnTail c (encodedPointStored s) := by
  obtain ⟨stack, _, status, pc, live⟩ := finishState s h.live
  refine ⟨pc.trans (by rw [h.pc, BitVec.add_assoc]; rfl),
    fragment_keepsText h.path c.encodingCode h.code, live, stack.trans h.stack, status.trans h.status,
    ?_, ?_⟩
  · rw [← link, byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro j
    apply h.outside
    intro out
    have here := caller_region_contains_offset _ c.returnFits j.val j.isLt
    exact c.outputShared _ out (.inr (.inr (.inr (.inr (.inr (.inl here))))))
  · intro i
    rw [← saved i, byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro j
    apply h.outside
    intro out
    have addr : c.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * (5 - i.val)) + BitVec.ofNat 64 j.val =
        (stackRegion c.cpu).base + BitVec.ofNat 64 (344 + 8 * (5 - i.val) + j.val) := by
      unfold stackRegion
      rw [BitVec.ofNat_add, BitVec.ofNat_add]
      bv_omega
    rw [addr] at out
    have here := caller_region_contains_offset _ c.stackValid (344 + 8 * (5 - i.val) + j.val) (by
      change 344 + 8 * (5 - i.val) + j.val < 392
      have := i.isLt
      have := j.isLt
      omega)
    exact c.stackOutput _ ⟨here, out⟩

end Crypto.Ed25519.PointEncode.X86_64
