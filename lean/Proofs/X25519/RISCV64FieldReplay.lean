import Proofs.X25519.RISCV64CallGrants
import Proofs.X25519Cswap.RISCV64Replay

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants loaded execute Replay observations)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.X25519.Ladder.ARM64 (slot_valid different_slots)

def fieldProgram : Work → List Crypto.Poly1305.RISCV64.Op
  | .add .. => Crypto.Ed25519.Add.RISCV64.program
  | .sub .. => Crypto.Ed25519.Sub.RISCV64.program
  | .scale .. => Crypto.X25519.MulA24.RISCV64.program
  | .mul .. => Crypto.X25519.Mul.Standard.RISCV64.program

def fieldRoutine : Work → Routine
  | .add .. => .add
  | .sub .. => .sub
  | .scale .. => .mulA24
  | .mul .. => .mul

structure FieldCode (base : Addr) (s : CPU) : Prop where
  bytes : ∀ r, loaded (Image.leaf r).bytes ((Image.leaf r).address base) s
  rights : ∀ r, CodeGrants (Image.leaf r).bytes ((Image.leaf r).address base) s

theorem FieldCode.at_call {base : Addr} {s : CPU} {i : Fin 24} (code : FieldCode base s)
    (effect : CallEffect base i s) : FieldCode base (called i s) := by
  refine ⟨?_, ?_⟩
  · intro r j hj
    change UInt8.ofBitVec ((called i s).mem.read8 _) = _
    rw [effect.memory]
    exact code.bytes r j hj
  · intro r
    refine ⟨(code.rights r).align, ?_⟩
    rw [effect.memory]
    exact (code.rights r).executable

def callEvents (i : Fin 24) (s : CPU) : List (List Access) :=
  symbolicTrace (prepare (argumentsAt i) ++ [callOp i]) s

def fieldEvents (i : Fin 24) (job : Work) (s : CPU) : List (List Access) :=
  callEvents i s ++ observations (fieldProgram job) (called i s)

theorem call_field_native {base : Addr} {s : CPU} {i : Fin 24} {job : Work}
    (start : s.pc = base + BitVec.ofNat 64 (prepareOffset i)) (top : CodeGrants instructions base s)
    (code : FieldCode base s) (area : InverseArea s) (plan : argumentsAt i = workArguments job) :
    NativePath base s (fieldEvents i job s) (execute (fieldProgram job) (called i s)) := by
  have effect := call_effect base i s start
  have image := code.at_call effect
  have target : (called i s).pc = (Image.leaf (fieldRoutine job)).address base := by
    rw [effect.target, plan]
    cases job <;> rfl
  have argument (index : Nat) (slot : Slot) (h : (workArguments job).localSlots[index]? = some slot) :
      (called i s).reg (BitVec.ofNat 5 (10 + index)) = s.reg 2 + BitVec.ofNat 64 slot.offset :=
    effect.arguments index slot (plan ▸ h)
  have actual : ∃ trace, Replay (Image.leaf (fieldRoutine job)).bytes ((Image.leaf (fieldRoutine job)).address base)
      (called i s) (fieldProgram job) trace (execute (fieldProgram job) (called i s)) := by
    cases job with
    | add dst lhs rhs =>
      have a := call_leaf_grants (image := Crypto.Ed25519.Add.RISCV64.leftLeaf) area effect (image.rights .add) lhs dst (argument 0 lhs rfl) (argument 2 dst rfl) rfl rfl rfl
      have b := call_leaf_grants (image := Crypto.Ed25519.Add.RISCV64.rightLeaf) area effect (image.rights .add) rhs dst (argument 1 rhs rfl) (argument 2 dst rfl) rfl rfl rfl
      obtain ⟨_, _, _, path⟩ := Crypto.Ed25519.Add.RISCV64.path _ target (image.bytes .add) a b
      exact ⟨_, path.full⟩
    | sub dst lhs rhs =>
      have a := call_leaf_grants (image := Crypto.Ed25519.Sub.RISCV64.leftLeaf) area effect (image.rights .sub) lhs dst (argument 0 lhs rfl) (argument 2 dst rfl) rfl rfl rfl
      have b := call_leaf_grants (image := Crypto.Ed25519.Sub.RISCV64.rightLeaf) area effect (image.rights .sub) rhs dst (argument 1 rhs rfl) (argument 2 dst rfl) rfl rfl rfl
      obtain ⟨_, _, _, path⟩ := Crypto.Ed25519.Sub.RISCV64.path _ target (image.bytes .sub) a b
      exact ⟨_, path.full⟩
    | scale dst src =>
      have a := call_leaf_grants (image := Crypto.X25519.MulA24.RISCV64.leaf) area effect (image.rights .mulA24) src dst (argument 0 src rfl) (argument 1 dst rfl) rfl rfl rfl
      obtain ⟨_, path⟩ := Crypto.X25519.MulA24.RISCV64.path target (image.bytes .mulA24) a
      exact ⟨_, path.full⟩
    | mul dst lhs rhs =>
      have dstPtr : (called i s).reg 12 = s.reg 2 + BitVec.ofNat 64 dst.offset := argument 2 dst rfl
      have lhsPtr : (called i s).reg 10 = s.reg 2 + BitVec.ofNat 64 lhs.offset := argument 0 lhs rfl
      have rhsPtr : (called i s).reg 11 = s.reg 2 + BitVec.ofNat 64 rhs.offset := argument 1 rhs rfl
      have stack : Crypto.X25519.Mul.Standard.RISCV64.stackBase (called i s) =
          (inverseArea (s.reg 2)).base + 176#64 := by
        unfold Crypto.X25519.Mul.Standard.RISCV64.stackBase inverseArea
        rw [effect.stack]
        simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
        rfl
      have aligned := area.aligned
      have grants : Crypto.X25519.Mul.Standard.RISCV64.Grants (called i s) := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · change ((called i s).reg 10).toNat % 8 = 0 ∧ (called i s).mem.canRead ((called i s).reg 10) 32 = true
          rw [lhsPtr, effect.memory]
          exact ⟨area.slot_align lhs, area.slot_read lhs⟩
        · change ((called i s).reg 11).toNat % 8 = 0 ∧ (called i s).mem.canRead ((called i s).reg 11) 32 = true
          rw [rhsPtr, effect.memory]
          exact ⟨area.slot_align rhs, area.slot_read rhs⟩
        · unfold Crypto.X25519.Mul.Standard.RISCV64.stackBase
          rw [effect.stack, BitVec.toNat_sub]
          change (2^64 - 64 + (s.reg 2).toNat) % 2^64 % 8 = 0
          omega
        · rw [stack, effect.memory]
          exact area.local_read 176 64 (by decide)
        · rw [stack, effect.memory]
          exact area.local_write 176 64 (by decide)
        · change ((called i s).reg 12).toNat % 8 = 0 ∧ (called i s).mem.canWrite ((called i s).reg 12) 32 = true
          rw [dstPtr, effect.memory]
          exact ⟨area.slot_align dst, area.slot_write dst⟩
      exact Crypto.X25519.Mul.Standard.RISCV64.native_trace _ target (image.bytes .mul) (image.rights .mul) grants
  obtain ⟨_, run⟩ := actual
  have decoder : (Image.leaf (fieldRoutine job)).decode = fun bytes =>
      (Crypto.Poly1305.RISCV64.decodeChunk bytes).map (fun op => .core (.core op)) := by cases job <;> rfl
  have native := NativePath.of_poly run decoder (image.bytes (fieldRoutine job)) (image.rights (fieldRoutine job))
  unfold fieldEvents callEvents
  rw [← run.observations_eq]
  exact (top_native_call i start top).append native

end Crypto.X25519.Ladder.RISCV64

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants loaded execute)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Keccak256 (byteLength)
open Crypto.X25519.Ladder.ARM64 (workSite workAt slot_valid different_slots)

theorem NativeImages.grants {base : Addr} {s : CPU} (images : NativeImages base s) (image : Image)
    (aligned : (image.address base).toNat % 2 = 0) :
    CodeGrants image.bytes (image.address base) s := by
  refine ⟨aligned, ?_⟩
  apply (allPerm_true_iff _ _ _ _).mpr
  intro j hj
  exact (allPerm_true_iff _ _ _ _).mp (images.placement image).executable j (by omega)

theorem Image.aligned {base : Addr} (image : Image) (even : base.toNat % 2 = 0) :
    (image.address base).toNat % 2 = 0 := by
  cases image with
  | top => exact even
  | leaf r =>
    have off : (BitVec.ofNat 64 (routineOffset r)).toNat % 2 = 0 := by cases r <;> decide
    change (base + BitVec.ofNat 64 (routineOffset r)).toNat % 2 = 0
    rw [BitVec.toNat_add]
    omega

theorem NativeImages.fields {base : Addr} {s : CPU} (images : NativeImages base s)
    (even : base.toNat % 2 = 0) : FieldCode base s :=
  ⟨fun i => images.bytes (.leaf i), fun i => images.grants (.leaf i) ((Image.leaf i).aligned even)⟩

theorem InverseArea.keep {base : Addr} {s out : CPU} {events : List (List Access)}
    (area : InverseArea s) (path : NativePath base s events out) (stack : out.reg 2 = s.reg 2) :
    InverseArea out := by
  refine ⟨stack ▸ area.available, stack ▸ area.aligned, stack ▸ area.valid, ?_, ?_⟩
  · intro p hp
    rw [stack] at hp
    exact path.readable p 1 (area.read p hp)
  · intro p hp
    rw [stack] at hp
    have h := area.write p hp
    change out.mem.allPerm (fun q => q.w && !q.x) p 1 = true
    apply (allPerm_true_iff _ _ _ _).mpr
    intro j hj
    rw [path.permissions]
    exact (allPerm_true_iff _ _ _ _).mp h j hj

theorem WorkCalls.replayed {base : Addr} {index n : Nat} {s out : CPU}
    (path : WorkCalls base index n s out) (pc : s.pc = base + BitVec.ofNat 64 (workPC index))
    (even : base.toNat % 2 = 0) (images : NativeImages base s) (area : InverseArea s) :
    ∃ events, NativePath base s events out := by
  induction path with
  | nil => exact ⟨[], .nil _⟩
  | @cons index count s mid out inside head spent tail ih =>
    let slot : Fin 18 := ⟨index, inside⟩
    let site := workSite slot
    let job := workAt slot
    have start : s.pc = base + BitVec.ofNat 64 (prepareOffset site) := by
      rw [workPC, dif_pos inside] at pc
      exact pc
    have replay := call_field_native start (images.grants .top even) (images.fields even) area (work_location slot).1
    have program : execute (fieldProgram job) (called site s) = executeWork site job s := by cases job <;> rfl
    have first := (spent.trans program.symm) ▸ replay
    have next := head.ret
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 4 = (4 : Addr) from rfl, ← BitVec.ofNat_add,
      (work_location slot).2] at next
    obtain ⟨_, rest⟩ := ih next (first.images images) (area.keep first (head.saved 2 (by simp [holdsWorkRegister])))
    exact ⟨_, first.append rest⟩

end Crypto.X25519.Ladder.RISCV64
