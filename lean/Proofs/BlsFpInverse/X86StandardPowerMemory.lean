import Proofs.BlsFpInverse.X86StandardPowerGeometry
import Proofs.P256ModPow.X86Memory
import Proofs.X86_64.Memory64

namespace Crypto.BlsFpInverse.X86_64.Standard

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (pushedMemory frame_saved_memory frame_saved_outside store64_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.P256.ModPow.X86_64 (read_word_of_agreement)

theorem power_return {fast : Bool} {base : Val} (c : Invocation fast base) :
    (powerEntry fast base c.cpu).mem.readSize .q ((powerEntry fast base c.cpu).regs.get .rsp) = base + 35#64 := by
  have sp := (call_restores_address 0 fast base (entered c.cpu)).2
  change (entryState fast base 0 (entered c.cpu)).regs.get .rsp = _ at sp
  unfold powerEntry
  rw [sp]
  change (((entered c.cpu).mem.writeSize .q (innerStack (entered c.cpu))
    (returnAddress base 0))).readSize .q (innerStack (entered c.cpu)) = _
  rw [Crypto.X86_64.read64_write64]
  change base + 30#64 + 5#64 = _
  rw [BitVec.add_assoc]
  rfl

theorem power_keeps_outside {fast : Bool} {base : Val} (c : Invocation fast base) (p : Val) (away : ¬ (frame c.cpu).Contains p) :
    (powerEntry fast base c.cpu).mem.read p = c.cpu.mem.read p := by
  change ((entered c.cpu).mem.writeSize .q (innerStack (entered c.cpu)) (returnAddress base 0)).read p = _
  have slot : innerStack (entered c.cpu) = (innerReturn c.cpu).base :=
    (call_restores_address 0 fast base _).2.symm.trans ((power_stack c).trans (inner_address c.cpu).symm)
  have skipSlot : 8 ≤ (p - innerStack (entered c.cpu)).toNat := by
    rw [slot]
    exact caller_outside_delta _ (inner_valid c) p (fun hit => away (inner_in_frame c hit))
  rw [store64_outside _ _ _ _ skipSlot, (prepare c.cpu c.active).memory, ← frame_saved_memory .entry c.cpu]
  have saved : (savedArea c.cpu).base = Crypto.HMACSHA256.X86_64.savedBase c.cpu := by
    change c.cpu.regs.get .rsp - 1000#64 + 952#64 = c.cpu.regs.get .rsp - 48#64
    bv_omega
  apply frame_saved_outside
  rw [← saved]
  have valid := regionSlice_valid (frame c.cpu) 952 48 c.frame_valid (by change 952 + 48 ≤ 1000; decide)
  exact caller_outside_delta _ valid p
    (fun hit => away (regionSlice_inside _ _ _ c.frame_valid (by change 952 + 48 ≤ 1000; decide) p hit))

theorem power_keeps_saved {fast : Bool} {base : Val} (c : Invocation fast base) (p : Val) (inside : (savedArea c.cpu).Contains p) :
    (powerEntry fast base c.cpu).mem.read p = (pushedMemory c.cpu 6).read p := by
  change ((entered c.cpu).mem.writeSize .q (innerStack (entered c.cpu)) (returnAddress base 0)).read p = _
  have slot : innerStack (entered c.cpu) = (innerReturn c.cpu).base :=
    (call_restores_address 0 fast base _).2.symm.trans ((power_stack c).trans (inner_address c.cpu).symm)
  have held : ¬(innerReturn c.cpu).Contains p := fun own =>
    regionSlices_disjoint (frame c.cpu) 936 8 952 48 c.frame_valid (by decide)
      (by change 952 + 48 ≤ 1000; decide) p ⟨own, inside⟩
  have skip : 8 ≤ (p - innerStack (entered c.cpu)).toNat := by
    rw [slot]
    exact caller_outside_delta _ (inner_valid c) p held
  rw [store64_outside _ _ _ _ skip, (prepare c.cpu c.active).memory]

theorem limbs_kept (before after : Mem) (r : Region) (valid : r.Valid) (width : 48 ≤ r.bytes)
    (same : ∀ p, r.Contains p → after.read p = before.read p) :
    readLimbs after r.base = readLimbs before r.base := by
  have first := read_word_of_agreement before after r valid same 0 (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at first
  unfold readLimbs
  rw [first, read_word_of_agreement before after r valid same 8 (by omega),
    read_word_of_agreement before after r valid same 16 (by omega),
    read_word_of_agreement before after r valid same 24 (by omega),
    read_word_of_agreement before after r valid same 32 (by omega),
    read_word_of_agreement before after r valid same 40 (by omega)]

theorem power_input_value {fast : Bool} {base : Val} (c : Invocation fast base) :
    (readLimbs (powerEntry fast base c.cpu).mem (inputArea c.cpu).base).value = inputValue c.cpu := by
  unfold inputValue
  rw [limbs_kept _ _ _ c.input.extent (by change 48 ≤ 48; decide)]
  intro p hit
  exact power_keeps_outside c p (fun h => c.stackInput p ⟨h, hit⟩)

end Crypto.BlsFpInverse.X86_64.Standard
