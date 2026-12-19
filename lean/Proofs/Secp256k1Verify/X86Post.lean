import Proofs.Secp256k1Verify.X86Scope

namespace Crypto.Secp256k1.Verify.X86_64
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

structure Published (base : BitVec 64) (s t : Cpu) : Prop where
  status : t.regs.get .rax = Verify.status (expected s)
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  live : t.ms = none
  unchanged : expected s = none → ∀ i : Fin 8,
    (byteView t.mem).cells (s.regs.get .rcx + BitVec.ofNat 64 i.val) =
      (byteView s.mem).cells (s.regs.get .rcx + BitVec.ofNat 64 i.val)
  result : ∀ b, expected s = some b → (byteView t.mem).read64 (s.regs.get .rcx) = Sign.bit64 b
  platform : FinishSHAPlatform t = FinishSHAPlatform s
  frame : ∀ p, (borrowScope base s).protected p → ¬ (borrowScope base s).exclusive p →
    (byteView t.mem).cells p = (byteView s.mem).cells p
  stackValid : (privateStack s).Valid
  stackLimit : (privateStack s).bytes + (returnSlot s).bytes = stackBytes
  capacity : (resultBuffer s).Valid ∧ (resultBuffer s).bytes = 8
  failure : Verify.status (expected s) ≠ 0 → ∀ i : Fin 8,
    (byteView t.mem).cells (s.regs.get .rcx + BitVec.ofNat 64 i.val) =
      (byteView s.mem).cells (s.regs.get .rcx + BitVec.ofNat 64 i.val)

variable {base a } {s t u : Cpu}

theorem Invocation.publish_result (c : Invocation base a s) (cert : VerifyResult s t)
    (platform : FinishSHAPlatform t = FinishSHAPlatform s)
    {m : Mem} (mem : KeepsBorrowed (borrowScope base s) t.mem.read m.read) :
    Published base s {t with mem := m} := by
  have cell (p) (hit : (borrowScope base s).protected p) :
      (byteView m).cells p = (byteView t.mem).cells p := by
    simp only [byteView,Arm64.Memory.ofFn,mem p hit]
  obtain ⟨v,cert,same⟩ := cert
  have valid : (resultBuffer s).Valid := c.outputArea.valid
  have inside (i : Nat) (hi : i < 8) : (borrowScope base s).protected (s.regs.get .rcx + BitVec.ofNat 64 i) :=
    .inr (.inr (caller_region_contains_offset _ valid i hi))
  have keep (p) (away : ¬ stackFootprint s p) : (byteView v.mem).cells p = (byteView s.mem).cells p := by
    rw [same p (fun hit => away (.inr hit))]
    simp only [byteView,Arm64.Memory.ofFn,framed_outside c.initial p (fun hit => away (.inl hit))]
  have unchanged (bad : expected s = none) (i : Fin 8) :
      (byteView m).cells (s.regs.get .rcx + BitVec.ofNat 64 i.val) = (byteView s.mem).cells (s.regs.get .rcx + BitVec.ofNat 64 i.val) := by
    have hit := caller_region_contains_offset _ valid i.val i.isLt
    rw [cell _ (inside i.val i.isLt),cert.memory,bad,answer]
    exact keep _ (fun h => h.elim (fun y => c.outFrame _ ⟨y,hit⟩) (fun y => c.outWork _ ⟨y,hit⟩))
  refine ⟨cert.status,cert.pc,cert.stack,cert.saved,cert.live,
    unchanged,?_,platform,?_,
    c.stack_extent.1,c.stack_extent.2,⟨valid,rfl⟩,?_⟩
  · intro b h
    have read : (byteView m).read64 (s.regs.get .rcx) = (byteView t.mem).read64 (s.regs.get .rcx) :=
      Crypto.HMACSHA256.ARM64.read64_eq_of_cells _ (fun i => cell _ (inside i.val i.isLt))
    rw [read,cert.memory,h,answer_read]
  · intro p hp off
    have away : 8 ≤ (p - s.regs.get .rcx).toNat := caller_outside_delta _ valid p (fun hit => off (.inr hit))
    rw [cell p hp,cert.memory,answer_away _ _ _ _ away]
    exact keep p (fun hit => off (.inl ((c.stack_bound.2.2 p).mp hit)))
  · intro nonzero
    apply unchanged
    cases h : expected s <;> simp [h,Verify.status] at nonzero ⊢

end Crypto.Secp256k1.Verify.X86_64
