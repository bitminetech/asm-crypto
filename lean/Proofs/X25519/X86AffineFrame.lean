import Proofs.X25519.X86AffineBody

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read byteView_write64)
open Crypto.ARM64.Imported (read8_of_cell caller_outside_delta write64_cells_outside)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.ChaCha20.X86_64 (execute)

private theorem slice128 (sp : Val) : regionSlice (inverseArea sp) 128 592 = callStackArea sp := by
  unfold regionSlice inverseArea callStackArea
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem field_offsets {authority : Authority} {sp p : Val} (area : InverseArea authority sp)
    (off : ¬(inverseArea sp).Contains p) :
    (∀ slot : Slot, 32 ≤ (p - (sp + BitVec.ofNat 64 slot.offset)).toNat) ∧
    80 ≤ (p - (sp - 80#64)).toNat := by
  have subregion (i n : Nat) (valid : i + n ≤ 720) :
      n ≤ (p - ((inverseArea sp).base + BitVec.ofNat 64 i)).toNat := by
    have fit : i + n ≤ (inverseArea sp).bytes := valid
    exact caller_outside_delta (regionSlice (inverseArea sp) i n)
      (regionSlice_valid _ _ _ area.valid fit) p
      (fun hit => off (regionSlice_inside _ _ _ area.valid fit p hit))
  refine ⟨?_, ?_⟩
  · intro slot
    have max : slot.offset ≤ 480 := by cases slot <;> decide
    have h := subregion (208 + slot.offset) 32 (by omega)
    have base : (inverseArea sp).base + BitVec.ofNat 64 208 = sp := BitVec.sub_add_cancel _ _
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, base] at h
    exact h
  · have h := subregion 128 80 (by decide)
    have subStart : (inverseArea sp).base + BitVec.ofNat 64 128 = (callStackArea sp).base :=
      congrArg Region.base (slice128 sp)
    rwa [subStart] at h

theorem LoopRun.keeps_area {base : Val} {a : Authority} {key n : Nat} {before after : Cpu}
    {previous last : Bool} (loop : LoopRun base a key n previous before last after)
    (p : Val) (area : InverseArea a (before.regs.get .rsp)) (off : ¬(inverseArea (before.regs.get .rsp)).Contains p) :
    after.mem.read p = before.mem.read p := by
  induction loop with
  | last round =>
    obtain ⟨fields, scratch⟩ := field_offsets area off
    exact read8_of_cell _ (round.cells p fields scratch)
  | more _ first _ rest =>
    obtain ⟨fields, scratch⟩ := field_offsets area off
    have next := rest (by rwa [first.sp]) (by rwa [first.sp])
    exact next.trans (read8_of_cell _ (first.cells p fields scratch))

theorem LoopRun.stack {base : Val} {a : Authority} {key n : Nat} {before after : Cpu}
    {previous last : Bool} (loop : LoopRun base a key n previous before last after) :
    after.regs.get .rsp = before.regs.get .rsp := by
  induction loop with
  | last round => exact round.sp
  | more _ first _ rest => exact rest.trans first.sp

theorem LoopRun.previous_bit {base : Val} {a : Authority} {key n : Nat} {before after : Cpu}
    {previous last : Bool} (loop : LoopRun base a key n previous before last after) :
    after.regs.get .r13 = BitVec.ofNat 64 last.toNat := by
  induction loop with
  | last round => exact round.previousBit
  | more _ first _ rest => exact rest

theorem LoopRun.live {base : Val} {a : Authority} {key n : Nat} {before after : Cpu}
    {previous last : Bool} (loop : LoopRun base a key n previous before last after) : after.ms = none := by
  induction loop with
  | last round => exact round.ready.live
  | more _ _ _ rest => exact rest

private theorem inverse_outside {base : Val} {a : Authority} {s out : Cpu}
    (inverse : InverseCall base a s out) (p : Val) (area : InverseArea a (s.regs.get .rsp))
    (off : ¬(inverseArea (s.regs.get .rsp)).Contains p) : out.mem.read p = s.mem.read p := by
  have slices := inverse_slices inverse.entry
  have sub {i n : Nat} (fits : i + n ≤ 720) : ¬(regionSlice (inverseArea (s.regs.get .rsp)) i n).Contains p :=
    fun hit => off (regionSlice_inside _ _ _ area.valid fits p hit)
  have callee := inverse.bytes p (fun hit => sub (by decide : 0 + 200 ≤ 720) (slices.stack ▸ hit))
    (fun hit => sub (by decide : 688 + 32 ≤ 720) (slices.output ▸ hit))
  have call : (called inverseSite s).mem.read p = s.mem.read p := by
    have gap := callOutside _ p (field_offsets area off).2
    rw [inverse.entry.memory, ← byteView_read, ← byteView_read, byteView_write64]
    exact read8_of_cell _ (write64_cells_outside _ _ _ _ gap)
  exact callee.trans call

theorem AffineBody.outside {base : Val} {a : Authority} {entry out : Cpu}
    (body : AffineBody base a entry out) (setup : InputEntry entry)
    (area : InverseArea a (entry.regs.get .rsp)) (p : Val)
    (off : ¬(inverseArea (entry.regs.get .rsp)).Contains p) :
    out.mem.read p = (afterInput entry).mem.read p := by
  obtain ⟨ladder, swapped, inverted, last, loop, swaps, inverse, final⟩ := body.parts
  have product := final.effect
  have frameLoop := loop.keeps_area p (by rwa [setup.stack]) (by rwa [setup.stack])
  have mask := final_mask ladder loop.live last loop.previous_bit
  have maskSP : (execute finalMask ladder).regs.get .rsp = ladder.regs.get .rsp := by
    rw [mask.1, Regs.get_set_ne _ _ _ _ (by decide)]
  have marked := maskSP.trans (loop.stack.trans setup.stack)
  have afterSwap := swaps.sp.trans marked
  have afterInv := inverse.stack.trans afterSwap
  obtain ⟨slots, scratch⟩ := field_offsets area off
  have beforeInverse := read8_of_cell p (swaps.cells p (by simpa only [marked] using slots)
    (by simpa only [marked] using scratch))
  have afterInverse := inverse_outside inverse p (by rwa [afterSwap]) (by rwa [afterSwap])
  have afterProduct := read8_of_cell p (product.cells p (by simpa only [afterInv] using slots .temp)
    (by simpa only [afterInv] using scratch))
  exact afterProduct.trans (afterInverse.trans (beforeInverse.trans
    ((congrArg (fun m : Mem => m.read p) mask.2.2.1).trans frameLoop)))

end Crypto.X25519.Ladder.X86_64
