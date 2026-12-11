import Proofs.KzgFrToBytes.X86Encoded

namespace Crypto.Kzg.FrToBytes.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset address_delta)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset frame_saved_word frame_saved_memory
  frame_saved_outside store64_outside returnCode return_run restoredState restored_stack_and_link
  restored_live restored_register)
open Crypto.Kzg.FrCanonical.X86_64 (stack locals nestedEntry within)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.X86_64 (savedReg byteView_read64)
open EthLib.Base.ByteOrder (toLE)

def finished {base : Val} (c : Invocation base) : Cpu := execute afterCall (childFinish c)

structure ReturnFacts {base : Val} (c : Invocation base) : Prop where
  returnStatus : (finished c).regs.get .rax = 0
  memory : (finished c).mem = (encoded (childFinish c)).mem
  pc : (finished c).rip = c.cpu.mem.readSize .q (stack c.cpu)
  stack : (finished c).regs.get .rsp = stack c.cpu + 8#64
  live : (finished c).ms = none
  saved : ∀ i : Fin 6, (finished c).regs.get (savedReg i) = c.cpu.regs.get (savedReg i)

abbrev ChildResult {base : Val} (c : Invocation base) :=
  Crypto.Kzg.FrCanonical.X86_64.Result c.child (childFinish c)

theorem Invocation.encoding_input {base : Val} (c : Invocation base) (result : ChildResult c) :
    EncodingInput (childFinish c) := by
  obtain ⟨_, sp, live, output⟩ := c.child_return result
  constructor
  · rw [sp]; exact (scratch_room c).1
  · rw [output]; exact c.outputValid
  · rw [sp, output]
    exact fun p ⟨a,b⟩ => c.stackOutput p ⟨owned_wide _ _ ((scratch_room c).2 _ a), b⟩
  · exact live

private theorem saves_address (s : Cpu) : savedBase s = (wideStack s).base + 184#64 := by
  simp only [savedBase, wideStack, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem parent_save_byte {base : Val} (c : Invocation base) (result : ChildResult c)
    (off : Nat) (bound : off < 56) :
    (encoded (childFinish c)).mem.read (savedBase c.cpu + BitVec.ofNat 64 off) =
      (Crypto.HMACSHA256.X86_64.pushedMemory c.cpu 6).read (savedBase c.cpu + BitVec.ofNat 64 off) := by
  let p := savedBase c.cpu + BitVec.ofNat 64 off
  have pos : p = (wideStack c.cpu).base + BitVec.ofNat 64 (184 + off) := by
    simp only [p, saves_address, BitVec.ofNat_add, BitVec.add_assoc]
  have inStack : (wideStack c.cpu).Contains p := by
    rw [pos]
    exact caller_region_contains_offset _ c.stackValid _ (by change 184 + off < 240; omega)
  have addr : p.toNat = (wideStack c.cpu).base.toNat + 184 + off := by
    have limit := c.stackValid
    change (wideStack c.cpu).base.toNat + 240 ≤ 2 ^ 64 at limit
    rw [pos, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 184 + off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (wideStack c.cpu).base.toNat + (184 + off) < 2 ^ 64)]
    omega
  have childOutput : ¬(Crypto.Kzg.FrCanonical.X86_64.outputRegion c.child.cpu).Contains p := by
    change ¬(Crypto.Kzg.FrCanonical.X86_64.outputRegion (called c.cpu)).Contains p
    rw [output_ptr]
    intro h
    have outer := c.stackValid
    change (wideStack c.cpu).base.toNat + 240 ≤ 2 ^ 64 at outer
    have scratch : (scratchRegion c.cpu).base = (wideStack c.cpu).base + 144#64 := by
      simp only [scratchRegion, locals, wideStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    have hi := h.2
    change p.toNat < (scratchRegion c.cpu).base.toNat + 32 at hi
    have add : ((wideStack c.cpu).base + 144#64).toNat = (wideStack c.cpu).base.toNat + 144 := by
      rw [BitVec.toNat_add]
      change (_ + 144) % 2 ^ 64 = _
      exact Nat.mod_eq_of_lt (by omega)
    rw [scratch, add, addr] at hi
    omega
  have childStack : ¬(Crypto.Kzg.FrCanonical.X86_64.ownedStack c.child.cpu).Contains p := by
    change ¬(Crypto.Kzg.FrCanonical.X86_64.ownedStack (called c.cpu)).Contains p
    unfold Crypto.Kzg.FrCanonical.X86_64.ownedStack
    rw [child_stack c]
    intro h
    have hi : p.toNat < (wideStack c.cpu).base.toNat + 136 := h.2
    omega
  have savedAway : 8 ≤ (p - nestedEntry c.cpu).toNat := by
    rw [pos, call_address, Crypto.ARM64.Imported.bv_add_sub_add_left, BitVec.toNat_sub, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 184 + off < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 136 < 2 ^ 64)]
    omega
  have enc := encoding_facts _ (c.encoding_input result)
  have avoidsOutput : ¬(Region.mk ((childFinish c).regs.get .rbx) 32).Contains p := by
    rw [(c.child_return result).2.2.2]
    exact fun h => c.stackOutput p ⟨inStack, h⟩
  rw [enc.frame _ avoidsOutput]
  exact (Crypto.Kzg.FrCanonical.X86_64.outside_writes c.child p childOutput childStack).trans (by
    change (called c.cpu).mem.read p = _
    rw [c.ready.memory, store64_outside _ _ _ _ savedAway])

private theorem parent_save_word {base : Val} (c : Invocation base) (result : ChildResult c)
    (off : Nat) (bound : off + 8 ≤ 56) :
    (encoded (childFinish c)).mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 off) =
      (Crypto.HMACSHA256.X86_64.pushedMemory c.cpu 6).readSize .q (savedBase c.cpu + BitVec.ofNat 64 off) := by
  apply Mem.readN_congr _ _ _ 8
  intro j byte
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact parent_save_byte c result _ (by omega)

private theorem original_link {base : Val} (c : Invocation base) :
    (Crypto.HMACSHA256.X86_64.pushedMemory c.cpu 6).readSize .q (stack c.cpu) =
      c.cpu.mem.readSize .q (stack c.cpu) := by
  apply Mem.readN_congr _ _ _ 8
  intro i fits
  have atLink : savedBase c.cpu + 48#64 = stack c.cpu := BitVec.sub_add_cancel _ _
  have place : stack c.cpu + BitVec.ofNat 64 i = savedBase c.cpu + BitVec.ofNat 64 (48 + i) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, atLink]
  have later : 48 ≤ (stack c.cpu + BitVec.ofNat 64 i - savedBase c.cpu).toNat := by
    rw [place, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 + i < 2 ^ 64)]
    omega
  have outside := frame_saved_outside .key c.cpu _ later
  rw [frame_saved_memory] at outside
  exact outside

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem Invocation.return_facts {base : Val} (c : Invocation base) (result : ChildResult c) : ReturnFacts c := by
  let mid := encoded (childFinish c)
  have enc := encoding_facts _ (c.encoding_input result)
  have saves : mid.regs.get .rsp + 40#64 = savedBase c.cpu := by
    rw [enc.stack, (c.child_return result).2.1, locals, stack, savedBase]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have link : mid.regs.get .rsp + 40#64 + 48#64 = stack c.cpu := by
    rw [saves]
    exact BitVec.sub_add_cancel _ _
  have live := enc.live.trans (c.child_return result).2.2.1
  have word : mid.mem.readSize .q (mid.regs.get .rsp + 40#64 + 48#64) = c.cpu.mem.readSize .q (stack c.cpu) := by
    rw [saves, parent_save_word c result 48 (by decide),
      show savedBase c.cpu + 48#64 = stack c.cpu from BitVec.sub_add_cancel _ _]
    exact original_link c
  have shape : finished c = restoredState mid 40#64 4 := by
    unfold finished afterCall
    rw [execute_append]
    exact return_run mid 40#64 4 live (by rw [word]; exact c.returnCanonical)
  obtain ⟨sp, ip, mem⟩ := restored_stack_and_link mid 40#64 4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [shape]
  · have unchanged : (restoredState mid 40#64 4).regs.get .rax = mid.regs.get .rax := by
      simp (config := {decide := true}) [restoredState, Crypto.HMACSHA256.X86_64.readyReturn,
        Crypto.HMACSHA256.X86_64.returnSlots, Crypto.HMACSHA256.X86_64.restoreSlot,
        Crypto.HMACSHA256.X86_64.releaseFrame, Regs.get_set_ne]
    exact unchanged.trans (enc.statusRegister.trans result.returnStatus)
  · exact mem
  · exact ip.trans word
  · rw [sp, show 56#64 = 48#64 + 8#64 from rfl, ← BitVec.add_assoc, link]
  · exact (restored_live _ _ _).trans live
  · intro i
    rw [restored_register, saves]
    change mid.mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) = _
    rw [parent_save_word c result _ (by unfold savedOffset; omega)]
    have original := frame_saved_word .key c.cpu i
    rw [frame_saved_memory] at original
    exact original

set_option maxRecDepth 16000 in
theorem Invocation.encoded_bytes {base : Val} (c : Invocation base) (result : ChildResult c) :
    toLE 32 (readLimbs (finished c).mem (outputRegion c.cpu).base).value =
      referenceBytes (toLE 32 (readLimbs c.cpu.mem (inputRegion c.cpu).base).value) := by
  have enc := encoding_facts _ (c.encoding_input result)
  obtain ⟨_, sp, _, out⟩ := c.child_return result
  rw [(c.return_facts result).memory, ← out, enc.words, encode_reversed, sp]
  have source : readLimbs (called c.cpu).mem (inputRegion c.cpu).base =
      readLimbs c.cpu.mem (inputRegion c.cpu).base := by
    simp only [readLimbs, ← byteView_read64]
    have read (off : Nat) (fit : off + 8 ≤ 32) := c.read_word _ c.inputValid c.stackInput off fit
    have zero := read 0 (by decide)
    simp only [BitVec.add_zero] at zero
    rw [zero, read 8 (by decide), read 16 (by decide), read 24 (by decide)]
  have canonical := result.bytes
  change toLE 32 (readLimbs (childFinish c).mem
    (Crypto.Kzg.FrCanonical.X86_64.outputRegion (called c.cpu)).base).value =
    Crypto.Kzg.FrCanonical.referenceBytes (toLE 32 (readLimbs (called c.cpu).mem
      (Crypto.Kzg.FrCanonical.X86_64.inputRegion (called c.cpu)).base).value) at canonical
  rw [input_ptr, output_ptr, source] at canonical
  rw [show locals c.cpu = (scratchRegion c.cpu).base from rfl, canonical]
  exact canonical_bytes _

end Crypto.Kzg.FrToBytes.X86_64
