import Proofs.Secp256k1PointMul.X86ChildGeometry
import Proofs.ARM64.ImportedCallerEntry

namespace Crypto.Secp256k1.PointMul.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_write64_outside_ne)
open Crypto.X86_64 (byteView byteView_read byteView_read64 byteView_write64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

set_option maxRecDepth 16000

theorem Child.call_permissions {base : Val} {a : Authority} {s : Cpu}
    (w : Work base a s) :
    ∀ p, Crypto.X86_64.DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p →
        canonical p = true ∧ a.writable p := by
  have writable := write_slot w 560 8 (by decide)
  have eq : (linkSlot s).base = s.regs.get .rsp - 8#64 := by
    rw [linkSlot, slot]
    change s.regs.get .rsp - 568#64 + 560#64 = s.regs.get .rsp - 8#64
    bv_omega
  rintro _ ⟨n, bound, rfl⟩
  apply writable.grant
  change (linkSlot s).Contains _
  rw [← eq]
  exact caller_region_contains_offset _ writable.valid n bound

theorem Child.keeps_push {base : Val} {a : Authority} {s t : Cpu} {c : Child}
    (w : Work base a s) (e : ChildEntered c base s t) (p : Val) (separate : ¬(linkSlot s).Contains p) :
    t.mem.read p = s.mem.read p := by
  have writable := write_slot w 560 8 (by decide)
  have addr : (linkSlot s).base = t.regs.get .rsp :=
    congrArg Crypto.Baseline.Region.base (linkSlot_address e)
  have away (j : Fin 8) : p ≠ s.regs.get .rsp - 8#64 + BitVec.ofNat 64 j.val := by
    intro equal
    apply separate
    rw [equal, ← e.stack, ← addr]
    exact caller_region_contains_offset _ writable.valid j.val j.isLt
  rw [e.memory, ← byteView_read, byteView_write64,
    read8_write64_outside_ne _ _ _ _ away, byteView_read]

theorem Child.keeps_table {base : Val} {a : Authority} {s t : Cpu} {c : Child}
    (w : Work base a s) (e : ChildEntered c base s t) :
    ∀ p, (tableAt base).Contains p → (byteView t.mem).cells p = (byteView s.mem).cells p := by
  intro p hit
  have away : ¬(linkSlot s).Contains p := by
    intro pushed
    apply w.apart p
    exact ⟨regionSlice_inside _ 560 8 w.readable.valid (by change 560 + 8 ≤ 856; decide) p pushed, hit⟩
  simp [byteView, Arm64.Memory.ofFn, Child.keeps_push w e p away]

theorem Work.after_push {base : Val} {a : Authority} {s t : Cpu} {events} {c : Child}
    (w : Work base a s) (e : ChildEntered c base s t) (path : LinkedReplay (family base) a s events t) :
    (∀ i, loaded ((family base).bytes i) ((family base).address i) t) ∧
    (readLimbs (byteView t.mem) (tableAt base).base).value = PointAdd.prime ∧
    (t.mem.readSize .q ((tableAt base).base + 32#64)).toNat = 0xd838091dd2253531 ∧
    (readLimbs (byteView t.mem) ((tableAt base).base + 272#64)).value = PointAdd.coefficient.raw.val := by
  have frame := Child.keeps_table w e
  have first := read_limbs_on w.table.valid frame 0 (by change 0 + 32 ≤ 304; decide)
  have next := read_word_on w.table.valid frame 32 (by change 32 + 8 ≤ 304; decide)
  have last := read_limbs_on w.table.valid frame 272 (by change 272 + 32 ≤ 304; decide)
  simp only [BitVec.add_zero] at first
  refine ⟨fun i => path.keeps_code ⟨(w.executable i).code, (w.executable i).separate⟩ (w.code i),
    (congrArg (·.value) first).trans w.primeWord, ?_, (congrArg (·.value) last).trans w.coefficientWord⟩
  rw [byteView_read64, next, ← byteView_read64]
  exact w.inverseWord

end Crypto.Secp256k1.PointMul.X86_64
