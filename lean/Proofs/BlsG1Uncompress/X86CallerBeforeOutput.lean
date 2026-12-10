import Proofs.BlsG1Uncompress.X86CallerGrants

set_option maxRecDepth 20000
namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (MemoryEffect byteView byteView_read)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def callerLocals (s : Cpu) : Region := regionSlice (callerFrame s) 0 1320

structure BeforeOutput (s t : Cpu) : Prop where
  output : t.regs.get .rbp = s.regs.get .rsi
  header : t.regs.get .r12 = (callerHeaderState s).regs.get .r12
  memory : ∀ p, ¬(callerLocals s).Contains p → t.mem.read p = (pushedMemory s 6).read p

theorem BeforeOutput.advance {s t u : Cpu} (fact : BeforeOutput s t)
    (output : u.regs.get .rbp = t.regs.get .rbp)
    (header : u.regs.get .r12 = t.regs.get .r12)
    (kept : ∀ p, ¬(callerLocals s).Contains p → u.mem.read p = t.mem.read p) :
    BeforeOutput s u :=
  ⟨output.trans fact.output, header.trans fact.header, fun p safe => (kept p safe).trans (fact.memory p safe)⟩

theorem caller_locals_valid {fast : Bool} {base : Val} {rights : Authority} {s : Cpu}
    (res : CallerResources fast base rights s) : (callerLocals s).Valid :=
  regionSlice_valid _ _ _ (caller_frame_valid res) (by change 1320 ≤ 1368; decide)

theorem caller_local_slice {fast : Bool} {base : Val} {rights : Authority} {s : Cpu}
    (res : CallerResources fast base rights s) (offset length : Nat) (fits : offset + length ≤ 1320)
    (p : Val) (within : (regionSlice (callerFrame s) offset length).Contains p) :
    (callerLocals s).Contains p := by
  have localBase : (callerLocals s).base = (callerFrame s).base := by
    unfold callerLocals regionSlice
    rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero]
  have baseValid := caller_frame_valid res
  have walk (off : Nat) (room : off ≤ 1320) :
      ((callerFrame s).base + BitVec.ofNat 64 off).toNat = (callerFrame s).base.toNat + off := by
    have roomZ : (callerFrame s).base.toNat + off < 2 ^ 64 := by
      change (callerFrame s).base.toNat + 1368 ≤ 2 ^ 64 at baseValid
      omega
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt roomZ]
  unfold Region.Contains at within ⊢
  change ((callerFrame s).base + BitVec.ofNat 64 offset).toNat ≤ p.toNat ∧
    p.toNat < ((callerFrame s).base + BitVec.ofNat 64 offset).toNat + length at within
  rw [walk offset (by omega)] at within
  rw [localBase]
  change _ ∧ p.toNat < (callerFrame s).base.toNat + 1320
  omega

theorem caller_local_write_frame {fast : Bool} {base : Val} {rights : Authority} {s : Cpu}
    (res : CallerResources fast base rights s) (offset : Nat) (size : Size) (fits : offset + size.bytes ≤ 1320)
    (ptr value : Val) (area : Region.mk ptr size.bytes = regionSlice (callerFrame s) offset size.bytes)
    (m : Mem) (p : Val) (safe : ¬(callerLocals s).Contains p) :
    (m.writeSize size ptr value).read p = m.read p := by
  apply MemoryEffect.frame (.write size ptr value)
  rintro ⟨j, bound, rfl⟩
  apply safe
  apply caller_local_slice res offset size.bytes fits
  rw [← area]
  have valid : (Region.mk ptr size.bytes).Valid := by
    rw [area]
    exact regionSlice_valid _ _ _ (caller_frame_valid res) (by change _ ≤ 1368; omega)
  exact caller_region_contains_offset _ valid j bound

theorem caller_local_link {fast : Bool} {base : Val} {rights : Authority} {s t : Cpu}
    (res : CallerResources fast base rights s) (stack : t.regs.get .rsp = s.regs.get .rsp - 264#64)
    (value : Val) (m : Mem) (p : Val) (safe : ¬(callerLocals s).Contains p) :
    (m.writeSize .q (t.regs.get .rsp - 8#64) value).read p = m.read p := by
  apply caller_local_write_frame res 1096 .q (by decide) _ _ _ _ _ safe
  rw [stack, regionSlice]
  congr 1
  change s.regs.get .rsp - 264#64 - 8#64 = s.regs.get .rsp - 1368#64 + 1096#64
  bv_omega

theorem caller_header_before_output {fast : Bool} {base : Val} {rights : Authority} {s : Cpu}
    (res : CallerResources fast base rights s) : BeforeOutput s (callerHeaderState s) := by
  have capture := capture_effect s res.live
  have h := read_header (Crypto.ChaCha20.X86_64.execute X86_64.capture s) capture.live
  change BeforeOutput s (step readHeader (Crypto.ChaCha20.X86_64.execute X86_64.capture s))
  refine ⟨?_, rfl, ?_⟩
  · rw [h.registers]
    simp [Regs.get_set_ne, capture.output]
  · intro p _
    rw [h.memory, capture.memory]

end Crypto.BlsG1Uncompress.X86_64

