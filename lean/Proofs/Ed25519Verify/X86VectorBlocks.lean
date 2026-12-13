import Proofs.Ed25519Verify.X86Vector
import Proofs.Ed25519Verify.X86DecodeAdmission

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (ObservedByte)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside stackRegion_slice stackRegion_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Native (VecOp VectorAccess vectorDecoded vectorRun vectorTrace vectorBytes vector_run vectorRun_effect)

inductive VectorBlock | prefix | zero | copyX | copyT

def VectorBlock.offset : VectorBlock → Nat
  | .prefix => 0x68
  | .zero => 0x108
  | .copyX => 0x137
  | .copyT => 0x16d

def VectorBlock.finish : VectorBlock → Nat
  | .prefix => 0xa2
  | .zero => 0x11e
  | .copyX => 0x154
  | .copyT => 0x18a

def VectorBlock.code : VectorBlock → List VecOp
  | .prefix => [.load .x0 .r12 0 6, .load .x1 .r12 16 7,
      .store .x0 .rsp 480 9, .store .x1 .rsp 496 9, .load .x0 .rbx 0 4, .load .x1 .rbx 16 5,
      .store .x0 .rsp 512 9, .store .x1 .rsp 528 9]
  | .zero => [.zero, .store .x0 .rsp 576 9, .store .x0 .rsp 592 9]
  | .copyX => [.load .x0 .rsp 0 5, .load .x1 .rsp 16 6,
      .store .x0 .rsp 256 9, .store .x1 .rsp 272 9]
  | .copyT => [.load .x0 .rsp 0 5, .load .x1 .rsp 16 6,
      .store .x0 .rsp 352 9, .store .x1 .rsp 368 9]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem VectorBlock.decoded (b : VectorBlock) : vectorDecoded b.offset b.code := by
  cases b <;> simp only [VectorBlock.code, VectorBlock.offset, vectorDecoded, VecOp.instr, VecOp.valid] <;>
    repeat' first | rfl | decide +kernel | constructor | left

theorem VectorBlock.limits (b : VectorBlock) : b.offset + vectorBytes b.code = b.finish := by
  cases b <;> rfl

theorem VectorBlock.pairTrace (b : VectorBlock) (pc : Val) (l r : Regs)
    (signature : l.get .r12 = r.get .r12) (key : l.get .rbx = r.get .rbx)
    (stack : l.get .rsp = r.get .rsp) :
    vectorTrace b.code pc l = vectorTrace b.code pc r := by
  cases b <;> simp only [VectorBlock.code, vectorTrace, VecOp.relativeAccess, signature, key, stack]

structure VectorInputs (scope : BorrowScope) (s : Cpu) : Prop where
  signature : ∀ j < 32, scope.protected (s.regs.get .r12 + BitVec.ofNat 64 j)
  key : ∀ j < 32, scope.protected (s.regs.get .rbx + BitVec.ofNat 64 j)
  writable : ∀ j < 616, scope.exclusive (s.regs.get .rsp + BitVec.ofNat 64 j)

private theorem vector_read16 {scope : BorrowScope} {p d : Val}
    (grant : ∀ j < 32, scope.protected (p + BitVec.ofNat 64 j))
    (dOff : Nat) (dx : d = BitVec.ofNat 64 dOff) (bound : dOff + 16 ≤ 32) :
    ∀ a, ObservedByte [⟨false, p + d, 16⟩] false a → scope.protected a := by
  rintro a ⟨access, here, flag, j, within, rfl⟩
  rw [List.mem_singleton] at here
  subst access
  change j < 16 at within
  rw [dx, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact grant _ (by omega)

private theorem vector_write16 {scope : BorrowScope} {p d : Val}
    (grant : ∀ j < 616, scope.exclusive (p + BitVec.ofNat 64 j))
    (dOff : Nat) (dx : d = BitVec.ofNat 64 dOff) (bound : dOff + 16 ≤ 616) :
    ∀ a, ObservedByte [⟨true, p + d, 16⟩] true a → scope.exclusive a := by
  rintro a ⟨access, here, flag, j, within, rfl⟩
  rw [List.mem_singleton] at here
  subst access
  change j < 16 at within
  rw [dx, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact grant _ (by omega)

private theorem no_vector_access {p : Val} {write : Bool} : ¬ObservedByte [] write p := by
  rintro ⟨_, present, _⟩
  exact List.not_mem_nil present

private theorem not_vector_read {p addr : Val} : ¬ObservedByte [⟨true, addr, 16⟩] false p := by
  rintro ⟨a, present, dir, _⟩
  rw [List.mem_singleton] at present
  subst a
  cases dir

private theorem not_vector_write {p addr : Val} : ¬ObservedByte [⟨false, addr, 16⟩] true p := by
  rintro ⟨a, present, dir, _⟩
  rw [List.mem_singleton] at present
  subst a
  cases dir

set_option maxHeartbeats 2500000 in
theorem VectorInputs.admit {scope s} (r : VectorInputs scope s) (b : VectorBlock) :
    VectorAccess scope b.code s.regs := by
  have stackRead (j : Nat) (fit : j < 32) : scope.protected (s.regs.get .rsp + BitVec.ofNat 64 j) :=
    .inr (r.writable j (by omega))
  intro op present
  cases b <;> simp only [VectorBlock.code, List.mem_cons, List.mem_singleton] at present
  all_goals repeat' (rcases present with present | present)
  all_goals first
    | exact ⟨fun _ h => (no_vector_access h).elim, fun _ h => (no_vector_access h).elim⟩
    | exact ⟨fun _ h => (not_vector_read h).elim, vector_write16 r.writable 480 rfl (by decide)⟩
    | exact ⟨fun _ h => (not_vector_read h).elim, vector_write16 r.writable 496 rfl (by decide)⟩
    | exact ⟨fun _ h => (not_vector_read h).elim, vector_write16 r.writable 512 rfl (by decide)⟩
    | exact ⟨fun _ h => (not_vector_read h).elim, vector_write16 r.writable 528 rfl (by decide)⟩
    | exact ⟨fun _ h => (not_vector_read h).elim, vector_write16 r.writable 576 rfl (by decide)⟩
    | exact ⟨fun _ h => (not_vector_read h).elim, vector_write16 r.writable 592 rfl (by decide)⟩
    | exact ⟨fun _ h => (not_vector_read h).elim, vector_write16 r.writable 256 rfl (by decide)⟩
    | exact ⟨fun _ h => (not_vector_read h).elim, vector_write16 r.writable 272 rfl (by decide)⟩
    | exact ⟨fun _ h => (not_vector_read h).elim, vector_write16 r.writable 352 rfl (by decide)⟩
    | exact ⟨fun _ h => (not_vector_read h).elim, vector_write16 r.writable 368 rfl (by decide)⟩
    | exact ⟨vector_read16 r.signature 0 rfl (by decide), fun _ h => (not_vector_write h).elim⟩
    | exact ⟨vector_read16 r.signature 16 rfl (by decide), fun _ h => (not_vector_write h).elim⟩
    | exact ⟨vector_read16 r.key 0 rfl (by decide), fun _ h => (not_vector_write h).elim⟩
    | exact ⟨vector_read16 r.key 16 rfl (by decide), fun _ h => (not_vector_write h).elim⟩
    | exact ⟨vector_read16 stackRead 0 rfl (by decide), fun _ h => (not_vector_write h).elim⟩
    | exact ⟨vector_read16 stackRead 16 rfl (by decide), fun _ h => (not_vector_write h).elim⟩

theorem VectorBlock.replay {scope base s} (b : VectorBlock)
    (pc : s.rip = base + BitVec.ofNat 64 b.offset) (live : s.ms = none)
    (text : loaded image base s) (inputs : VectorInputs scope s)
    (held : ∀ j < byteLength image, scope.protected (base + BitVec.ofNat 64 j))
    (stable : ∀ j < byteLength image, ¬scope.exclusive (base + BitVec.ofNat 64 j)) :
    Native.Replay scope s (vectorTrace b.code s.rip s.regs) (vectorRun b.code s) ∧
      (vectorRun b.code s).rip = base + BitVec.ofNat 64 b.finish ∧
      (vectorRun b.code s).regs = s.regs ∧ (vectorRun b.code s).ms = none := by
  have effect := vectorRun_effect b.code s
  refine ⟨vector_run b.decoded pc live text (inputs.admit b) held stable, ?_, effect.2.1, effect.2.2.trans live⟩
  rw [effect.1, pc, BitVec.add_assoc, ← BitVec.ofNat_add, b.limits]

#print axioms VectorBlock.replay

end Crypto.Ed25519.Verify.X86_64
