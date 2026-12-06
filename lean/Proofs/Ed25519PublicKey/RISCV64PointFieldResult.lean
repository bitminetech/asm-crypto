import Proofs.Ed25519PublicKey.RISCV64PointFieldCall

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.X25519.Add.RISCV64 (memoryWords)

def pointAt (s : CPU) (p : Addr) : Crypto.Ed25519.PublicKey.PointWords :=
  ⟨fieldAt s p, fieldAt s (p + 32#64), fieldAt s (p + 64#64), fieldAt s (p + 96#64)⟩

private theorem wordAgrees (s t : CPU) (p : Addr) (off : Nat) (fit : off + 8 ≤ 32)
    (same : ∀ j : Fin 32, t.mem.cells (p + BitVec.ofNat 64 j.val) =
      s.mem.cells (p + BitVec.ofNat 64 j.val)) :
    t.mem.read64 (p + BitVec.ofNat 64 off) = s.mem.read64 (p + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact same ⟨off + j.val, by have := j.isLt; omega⟩

theorem fieldAt_agrees (s t : CPU) (p : Addr) (same : ∀ j : Fin 32,
    t.mem.cells (p + BitVec.ofNat 64 j.val) = s.mem.cells (p + BitVec.ofNat 64 j.val)) :
    fieldAt t p = fieldAt s p := by
  have a : t.mem.read64 p = s.mem.read64 p := by simpa using wordAgrees s t p 0 (by decide) same
  have b : t.mem.read64 (p + 8) = s.mem.read64 (p + 8) := wordAgrees s t p 8 (by decide) same
  have c : t.mem.read64 (p + 16) = s.mem.read64 (p + 16) := wordAgrees s t p 16 (by decide) same
  have d : t.mem.read64 (p + 24) = s.mem.read64 (p + 24) := wordAgrees s t p 24 (by decide) same
  simp only [fieldAt, memoryWords, a, b, c, d]

private theorem fieldAt_same (s t : CPU) (same : t.mem = s.mem) (p : Addr) :
    fieldAt t p = fieldAt s p := by simp only [fieldAt, memoryWords, same]

structure PointFieldCallResult (call : PointCall) (base : Addr) (s out : CPU) : Prop where
  value : call.operation.reference (fieldAt s (call.left.address s)) (fieldAt s (argumentRight call s))
    (fieldAt out (call.destination.address s))
  pc : out.pc = base + BitVec.ofNat 64 call.callOffset + 4#64
  registers : ∀ r : Reg, fieldKeeps r → out.reg r = s.reg r
  untouched : ∀ p : Addr, 32 ≤ (p - call.destination.address s).toNat →
    (call.operation = .mul → 64 ≤ (p - (s.reg 2#5 - 64#64)).toNat) →
    out.mem.cells p = s.mem.cells p

theorem pointFieldCall_result (f : PointOperation) (call : PointCall) (base : Addr) (s : CPU)
    (site : (Crypto.Poly1305.RISCV64.execute call.prepare s).pc = base + BitVec.ofNat 64 call.callOffset)
    (link : (base + BitVec.ofNat 64 call.callOffset + 4#64).toNat % 2 = 0) :
    PointFieldCallResult call base s (call.returned f s) := by
  let entry := call.entry f s
  let out := call.returned f s
  have setup : PointFieldEntered f call base s entry := pointField_entered f call base s site
  have field : FieldSerialResult call.operation entry out :=
    field_result call.operation entry (by rw [setup.ret]; exact link)
  have sp : entry.reg 2#5 = s.reg 2#5 := setup.kept _ (.inl rfl)
  refine ⟨?_, field.pc.trans setup.ret, fun r keep => (field.registers r keep).trans (setup.kept r keep), ?_⟩
  · have correct := field.value
    rw [setup.lhs, setup.rhs, setup.dst, fieldAt_same s entry setup.mem, fieldAt_same s entry setup.mem] at correct
    exact correct
  · intro p output stack
    have frame : fieldOutside call.operation entry p := by
      unfold fieldOutside
      rw [setup.dst, sp]
      exact ⟨output, stack⟩
    rw [field.memory p frame, setup.mem]

end Crypto.Ed25519.PublicKey.RISCV64
