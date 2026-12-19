import Proofs.Secp256k1Sign.X86Scope

namespace Crypto.Secp256k1.Sign.X86_64
open Crypto.Baseline (BorrowScope Authority CallAccess)
open X86 Crypto.X86_64
open Crypto.HMACSHA256.X86_64
open PointAdd.X86_64 (fieldCode fieldImage)
open Crypto.Keccak256 (byteLength)
set_option maxRecDepth 26000
set_option maxHeartbeats 3800000
open Crypto.Baseline (KeepsBorrowed Region)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset caller_outside_delta)
open Crypto.X86_64 (savedReg)
attribute [local irreducible] expected tested framed

structure Published (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (s t : Cpu) : Prop where
  status : t.regs.get .rax = BitVec.ofNat 64 (expected s).status
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  live : t.ms = none
  unchanged : (expected s).output = none → ∀ i : Fin 64,
    (byteView t.mem).cells (s.regs.get .rdx + BitVec.ofNat 64 i.val) =
      (byteView s.mem).cells (s.regs.get .rdx + BitVec.ofNat 64 i.val)
  length : ∀ b, (expected s).output = some b → b.size = 64
  byte : ∀ b, (expected s).output = some b → ∀ i : Fin b.size,
    (byteView t.mem).read8 (s.regs.get .rdx + BitVec.ofNat 64 i.val) = (b[i.val]).toBitVec
  platform : FinishSHAPlatform t = FinishSHAPlatform s
  frame : ∀ p, (borrowScope fast os base s).protected p → ¬ (borrowScope fast os base s).exclusive p →
    (byteView t.mem).cells p = (byteView s.mem).cells p
  stackValid : (privateStack s).Valid
  stackLimit : (privateStack s).bytes + (returnSlot s).bytes = stackBytes
  capacity : (resultBuffer s).Valid ∧ (resultBuffer s).bytes = 64
  failure : (expected s).status ≠ 0 → ∀ i : Fin 64,
    (byteView t.mem).cells (s.regs.get .rdx + BitVec.ofNat 64 i.val) =
      (byteView s.mem).cells (s.regs.get .rdx + BitVec.ofNat 64 i.val)

variable {fast os base a } {s t u : Cpu}

theorem Invocation.publish_result (c : Invocation fast os base a s) (cert : SignResult s t)
    (platform : FinishSHAPlatform t = FinishSHAPlatform s)
    {m : Mem} (mem : KeepsBorrowed (borrowScope fast os base s) t.mem.read m.read) :
    Published fast os base s {t with mem := m} := by
  have cell (p) (hit : (borrowScope fast os base s).protected p) :
      (byteView m).cells p = (byteView t.mem).cells p := by
    simp only [byteView,Arm64.Memory.ofFn,mem p hit]
  have valid : (resultBuffer s).Valid := c.area.valid
  have inside (i : Nat) (hi : i < 64) : (borrowScope fast os base s).protected (s.regs.get .rdx + BitVec.ofNat 64 i) :=
    .inr (.inr (caller_region_contains_offset _ valid i hi))
  have unchanged := fun bad (i : Fin 64) => (cell _ (inside i.val i.isLt)).trans (cert.unchanged bad i)
  refine ⟨cert.status,cert.pc,cert.stack,cert.saved,cert.live,
    unchanged,cert.length,?_,platform,?_,
    c.stack_extent.1,c.stack_extent.2,⟨valid,rfl⟩,?_⟩
  · intro bytes h i
    have fit : i.val < 64 := by rw [← cert.length bytes h]; exact i.isLt
    exact (read8_of_cell _ (cell _ (inside i.val fit))).trans (cert.byte bytes h i)
  · intro p hp off
    exact (cell p hp).trans (cert.outside _ (fun hit => off (.inl ((c.stack_bound.2.2 p).mp hit)))
      (caller_outside_delta _ valid p (fun hit => off (.inr hit))))
  · intro nonzero
    apply unchanged
    cases h : expected s <;> simp [h,Result.status,Result.output] at nonzero ⊢

end Crypto.Secp256k1.Sign.X86_64
