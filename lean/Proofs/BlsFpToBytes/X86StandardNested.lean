import Proofs.BlsFpToBytes.X86StandardCall
import Proofs.KzgFrCanonical.X86Memory
import Proofs.BlsFpCanonical.X86StandardMemory

namespace Crypto.BlsFpToBytes.X86_64.StandardCall
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.X86_64 (store64_outside savedBase frame_saved_outside frame_saved_memory)
open Crypto.BlsFpCanonical.X86_64.StandardCall (within stack locals nestedEntry)
open Crypto.Kzg.FrCanonical.X86_64 (outside_offset)
open Crypto.X86_64 (read64_write64)
open Crypto.X86_64.FieldReplay (loaded)

def scratchRegion (s : Cpu) : Region := ⟨locals s, 48⟩
def callWrites (s : Cpu) : Region := ⟨nestedEntry s, 112⟩

theorem call_address (s : Cpu) : nestedEntry s = (wideStack s).base + 168#64 := by
  simp only [nestedEntry, wideStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem call_region {base : Val} (c : Invocation base) :
    (callWrites c.cpu).Valid ∧ (∀ p, (callWrites c.cpu).Contains p → (wideStack c.cpu).Contains p) := by
  have region := within _ c.stackValid 168 112 (by decide) (by change 168 + 112 ≤ 288; decide)
  simpa only [callWrites, call_address] using region

theorem Invocation.call_frame {base : Val} (c : Invocation base) (p : Val)
    (outside : ¬(callWrites c.cpu).Contains p) : (called c.cpu).mem.read p = c.cpu.mem.read p := by
  have away : 112 ≤ (p - nestedEntry c.cpu).toNat := caller_outside_delta _ (call_region c).1 p outside
  have saved : savedBase c.cpu = nestedEntry c.cpu + 64#64 := by
    simp only [savedBase, nestedEntry, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have saves : 48 ≤ (p - savedBase c.cpu).toNat := by
    rw [saved]
    exact outside_offset _ _ 112 64 48 (by decide) away
  have original := frame_saved_outside .key c.cpu p saves
  rw [frame_saved_memory] at original
  rw [c.ready.memory, store64_outside _ _ _ _ (Nat.le_trans (by decide : 8 ≤ 112) away)]
  exact original

theorem Invocation.loaded_after_call {base : Val} (c : Invocation base) (r : Image) :
    loaded r.bytes (r.address base) (called c.cpu) := by
  intro i fits
  have p := caller_region_contains_offset _ (c.imageValid r) i fits
  have same := c.call_frame _ (fun held => c.stackImages r _ ⟨(call_region c).2 _ held, p⟩)
  exact (congrArg UInt8.ofBitVec same).trans (c.images r i fits)

theorem Invocation.read_word {base : Val} (c : Invocation base) (r : Region)
    (valid : r.Valid) (apart : (wideStack c.cpu).Disjoint r) (off : Nat) (fits : off + 8 ≤ r.bytes) :
    (called c.cpu).mem.readSize .q (r.base + BitVec.ofNat 64 off) = c.cpu.mem.readSize .q (r.base + BitVec.ofNat 64 off) := by
  apply Mem.readN_congr _ _ _ 8
  intro j hj
  apply c.call_frame
  intro written
  apply apart _ ⟨(call_region c).2 _ written, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset r valid _ (by omega)

theorem child_stack {base : Val} (c : Invocation base) :
    Crypto.BlsFpCanonical.X86_64.StandardCall.wideStack (called c.cpu) = ⟨(wideStack c.cpu).base, 176⟩ := by
  unfold Crypto.BlsFpCanonical.X86_64.StandardCall.wideStack
  rw [show stack (called c.cpu) = nestedEntry c.cpu from c.ready.stack]
  simp only [nestedEntry, wideStack, BitVec.sub_sub]
  rfl

private theorem scratch_addr (s : Cpu) : (scratchRegion s).base = (wideStack s).base + 176#64 := by
  simp only [scratchRegion, locals, wideStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem scratch_room {base : Val} (c : Invocation base) :
    (scratchRegion c.cpu).Valid ∧ (∀ p, (scratchRegion c.cpu).Contains p → (ownedStack c.cpu).Contains p) := by
  have valid := c.stackValid
  have owned : (ownedStack c.cpu).Valid := by
    change (wideStack c.cpu).base.toNat + 288 ≤ 2 ^ 64 at valid
    change (wideStack c.cpu).base.toNat + 280 ≤ 2 ^ 64
    omega
  have inner := within _ owned 176 48 (by decide) (by change 176 + 48 ≤ 280; decide)
  have address : locals c.cpu = (ownedStack c.cpu).base + BitVec.ofNat 64 176 := scratch_addr c.cpu
  unfold scratchRegion
  rw [address]
  exact inner

private theorem child_room {base : Val} (c : Invocation base) :
    (Crypto.BlsFpCanonical.X86_64.StandardCall.wideStack (called c.cpu)).Valid ∧
      (∀ p, (Crypto.BlsFpCanonical.X86_64.StandardCall.wideStack (called c.cpu)).Contains p → (wideStack c.cpu).Contains p) := by
  rw [child_stack c]
  have inside := within _ c.stackValid 0 176 (by decide) (by change 0 + 176 ≤ 288; decide)
  simpa only [BitVec.add_zero] using inside

theorem child_owned {base : Val} (c : Invocation base) (p : Val)
    (inside : (Crypto.BlsFpCanonical.X86_64.StandardCall.ownedStack (called c.cpu)).Contains p) : (ownedStack c.cpu).Contains p := by
  unfold Crypto.BlsFpCanonical.X86_64.StandardCall.ownedStack at inside
  rw [child_stack] at inside
  have place : p.toNat < (wideStack c.cpu).base.toNat + 168 := inside.2
  exact ⟨inside.1, by change p.toNat < (wideStack c.cpu).base.toNat + 280; omega⟩

theorem owned_wide (s : Cpu) (p : Val) (h : (ownedStack s).Contains p) : (wideStack s).Contains p := by
  have place : p.toNat < (wideStack s).base.toNat + 280 := h.2
  exact ⟨h.1, by change p.toNat < (wideStack s).base.toNat + 288; omega⟩

theorem child_scratch_disjoint {base : Val} (c : Invocation base) :
    (Crypto.BlsFpCanonical.X86_64.StandardCall.wideStack (called c.cpu)).Disjoint (scratchRegion c.cpu) := by
  intro p ⟨stack, out⟩
  rw [child_stack c] at stack
  have hi : p.toNat < (wideStack c.cpu).base.toNat + 176 := stack.2
  have outer := c.stackValid
  change (wideStack c.cpu).base.toNat + 288 ≤ 2 ^ 64 at outer
  have lo := out.1
  rw [scratch_addr, BitVec.toNat_add, Nat.mod_eq_of_lt (by change (wideStack c.cpu).base.toNat + 176 < 2 ^ 64; omega)] at lo
  change (wideStack c.cpu).base.toNat + 176 ≤ p.toNat at lo
  omega

theorem child_link {base : Val} (c : Invocation base) :
    (called c.cpu).mem.readSize .q ((called c.cpu).regs.get .rsp) = continueAt base := by
  rw [c.ready.memory, c.ready.stack, read64_write64]

private theorem stack_align {base : Val} (c : Invocation base) : (stack (called c.cpu)).toNat % 16 = 8 := by
  rw [show stack (called c.cpu) = nestedEntry c.cpu from c.ready.stack, nestedEntry, BitVec.toNat_sub,
    Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64)]
  have h := c.stackAlign
  change (2 ^ 64 - 112 + (stack c.cpu).toNat) % 16 = 8
  omega

private theorem scratch_align {base : Val} (c : Invocation base) : (scratchRegion c.cpu).base.toNat % 8 = 0 := by
  change (stack c.cpu - 104#64).toNat % 8 = 0
  rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
  have h := c.stackAlign
  change (2 ^ 64 - 104 + (stack c.cpu).toNat) % 8 = 0
  omega

theorem input_ptr {base : Val} (c : Invocation base) :
    Crypto.BlsFpCanonical.X86_64.StandardCall.inputRegion (called c.cpu) = inputRegion c.cpu := by
  unfold Crypto.BlsFpCanonical.X86_64.StandardCall.inputRegion
  rw [c.ready.source]
  rfl

theorem output_ptr {base : Val} (c : Invocation base) :
    Crypto.BlsFpCanonical.X86_64.StandardCall.outputRegion (called c.cpu) = scratchRegion c.cpu := by
  unfold Crypto.BlsFpCanonical.X86_64.StandardCall.outputRegion
  rw [c.ready.destination]
  rfl

theorem Invocation.input_words {base : Val} (c : Invocation base) :
    Crypto.BlsFpMul.X86_64.StandardCall.readLimbs (called c.cpu).mem (inputRegion c.cpu).base =
      Crypto.BlsFpMul.X86_64.StandardCall.readLimbs c.cpu.mem (inputRegion c.cpu).base := by
  have word (off : Nat) (fits : off + 8 ≤ 48) :=
    c.read_word _ c.inputValid c.stackInput off fits
  unfold Crypto.BlsFpMul.X86_64.StandardCall.readLimbs
  rw [show (called c.cpu).mem.readSize .q (inputRegion c.cpu).base =
    c.cpu.mem.readSize .q (inputRegion c.cpu).base from by simpa only [BitVec.add_zero] using word 0 (by decide),
    word 8 (by decide), word 16 (by decide), word 24 (by decide), word 32 (by decide), word 40 (by decide)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem pool_word {base : Val} (c : Invocation base) (off : Nat) (fit : off + 8 ≤ 56) :
    Crypto.BlsFpMul.X86_64.StandardCall.constantWord (called c.cpu) (Crypto.BlsFpCanonical.X86_64.StandardCall.multiplyBase (canonicalBase base)) off =
      Crypto.BlsFpMul.X86_64.StandardCall.constantWord c.cpu (Crypto.BlsFpCanonical.X86_64.StandardCall.multiplyBase (canonicalBase base)) off := by
  have read := c.read_word _ c.constantsValid c.stackConstants off fit
  simpa only [Crypto.BlsFpMul.X86_64.StandardCall.constantWord, constantsRegion, Crypto.BlsFpCanonical.X86_64.StandardCall.constantsRegion,
    Crypto.BlsFpMul.X86_64.StandardCall.poolRegion, Crypto.BlsFpMul.X86_64.StandardCall.modulusAddress, BitVec.ofNat_add, BitVec.add_assoc] using read

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
def Invocation.child {base : Val} (c : Invocation base) : Crypto.BlsFpCanonical.X86_64.StandardCall.Invocation (canonicalBase base) where
  cpu := called c.cpu
  authority := c.authority
  pc := c.ready.pc
  live := c.ready.live
  code := c.loaded_after_call (.child .wrapper)
  multiplyImage := c.loaded_after_call (.child .callee)
  stackAlign := stack_align c
  inputAlign := by rw [input_ptr]; exact c.inputAlign
  outputAlign := by rw [output_ptr]; exact scratch_align c
  constantsAlign := c.constantAlign
  stackValid := (child_room c).1
  codeValid := c.imageValid (.child .wrapper)
  calleeValid := c.imageValid (.child .callee)
  inputValid := by rw [input_ptr]; exact c.inputValid
  outputValid := by rw [output_ptr]; exact (scratch_room c).1
  constantsValid := c.constantsValid
  stackInput := by rw [input_ptr]; exact fun p ⟨a, b⟩ => c.stackInput p ⟨(child_room c).2 p a, b⟩
  stackOutput := by rw [output_ptr]; exact child_scratch_disjoint c
  stackConstants := fun p ⟨a, b⟩ => c.stackConstants p ⟨(child_room c).2 p a, b⟩
  stackCode := fun p ⟨a, b⟩ => c.stackImages (.child .wrapper) p ⟨(child_room c).2 p a, b⟩
  stackCallee := fun p ⟨a, b⟩ => c.stackImages (.child .callee) p ⟨(child_room c).2 p a, b⟩
  outputCode := by
    rw [output_ptr]
    exact fun p ⟨a, b⟩ => c.stackImages (.child .wrapper) p ⟨owned_wide _ _ ((scratch_room c).2 p a), b⟩
  outputCallee := by
    rw [output_ptr]
    exact fun p ⟨a, b⟩ => c.stackImages (.child .callee) p ⟨owned_wide _ _ ((scratch_room c).2 p a), b⟩
  outputConstants := by
    rw [output_ptr]
    exact fun p ⟨a, b⟩ => c.stackConstants p ⟨owned_wide _ _ ((scratch_room c).2 p a), b⟩
  codeRights := c.imageRights (.child .wrapper)
  calleeRights := c.imageRights (.child .callee)
  codeReadOnly := c.codeReadOnly
  readInput := by rw [input_ptr]; exact c.readInput
  readConstants := c.readConstants
  readStack := fun p h => c.readStack p ((child_room c).2 p h)
  writeStack := fun p h => c.writeStack p (child_owned c p h)
  writeOutput := by rw [output_ptr]; exact fun p h => c.writeStack p ((scratch_room c).2 p h)
  returnCanonical := (congrArg canonical (child_link c)).trans c.nextCanonical
  shares := by
    rw [input_ptr, output_ptr]
    exact fun p ⟨inside, input⟩ => c.stackInput p ⟨owned_wide _ _ ((scratch_room c).2 p inside), input⟩
  inputCanonical := by
    rw [input_ptr, c.input_words]
    exact c.inputCanonical
  modulusImage := by
    let table := Crypto.BlsFpMul.X86_64.StandardCall.modulusAddress
      (Crypto.BlsFpCanonical.X86_64.StandardCall.multiplyBase (canonicalBase base))
    have word (off : Nat) (fits : off + 8 ≤ 56) :
        (called c.cpu).mem.readSize .q (table + BitVec.ofNat 64 off) =
        c.cpu.mem.readSize .q (table + BitVec.ofNat 64 off) :=
      c.read_word _ c.constantsValid c.stackConstants off fits
    have first : (called c.cpu).mem.readSize .q table = c.cpu.mem.readSize .q table :=
      by simpa only [BitVec.add_zero] using word 0 (by decide)
    unfold Crypto.BlsFpMul.X86_64.StandardCall.modulusWords
    change Crypto.BlsFpNeg.Words.mk ((called c.cpu).mem.readSize .q table)
      ((called c.cpu).mem.readSize .q (table + 8#64))
      ((called c.cpu).mem.readSize .q (table + 16#64))
      ((called c.cpu).mem.readSize .q (table + 24#64))
      ((called c.cpu).mem.readSize .q (table + 32#64))
      ((called c.cpu).mem.readSize .q (table + 40#64)) = _
    rw [first, word 8 (by decide), word 16 (by decide), word 24 (by decide), word 32 (by decide), word 40 (by decide)]
    exact c.modulusImage
  inverseImage := (pool_word c 48 (by decide)).trans c.inverseImage

end Crypto.BlsFpToBytes.X86_64.StandardCall
