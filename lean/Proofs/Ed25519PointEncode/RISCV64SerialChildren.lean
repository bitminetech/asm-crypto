import Proofs.Ed25519PointEncode.RISCV64ChildReturns
import Proofs.Ed25519PointEncode.RISCV64FieldExecution

namespace Crypto.Ed25519.PointEncode.RISCV64

open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (address_reconstruct allPerm_true_iff)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace CallerText)

def idleSchedule (P : Addr → Prop) : MemorySchedule P where
  advance := fun _ s => s.mem
  preserves := fun _ _ _ _ => rfl

private def idleEvent : AccessEvent := ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩

private theorem idleAllowed (scope : BorrowScope) : EnvironmentAccess scope idleEvent :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

private theorem idleState {P : Addr → Prop} (tick : Nat) (s : CPU) :
    s.write ((idleSchedule P).advance tick s) = s := by cases s; rfl

private theorem serial {image : List (Array UInt8)} {base : Addr} {P : Addr → Prop} {tick : Nat}
    {s out : CPU} {ops : List Op} {events : List (List Access)}
    (ran : ScheduledExecution image base (idleSchedule P) tick s ops events out) :
    Replay image base s ops events out := by
  induction ran with
  | nil => exact .nil _
  | step fetched grants tail ih =>
    rw [idleState] at fetched grants ih ⊢
    exact .step fetched grants ih

theorem regionRAM (area : Region) (ram : RAMWindow area.base area.bytes) (p : Addr) (member : area.Contains p) :
    RAMWindow p 1 := by
  let i := p.toNat - area.base.toNat
  have valid : area.base.toNat ≤ p.toNat ∧ p.toNat < area.base.toNat + area.bytes := member
  have offset : p = area.base + BitVec.ofNat 64 i :=
    (address_reconstruct _ _).symm.trans (by
      rw [BitVec.toNat_sub_of_le (show area.base ≤ p from valid.1)])
  rw [offset]
  exact ram.offset (by dsimp [i]; omega) (by decide)

theorem rootRAM {base : Addr} (c : Invocation base) (p : Addr) (h : (borrow base c.cpu).protected p) :
    RAMWindow p 1 := by
  rcases h with ((enc | pow | mul | freeze | exponent | input) | (stk | out))
  · exact regionRAM _ c.text.ram p enc
  · exact regionRAM (Crypto.Ed25519.FePow.RISCV64.entryRegion (powerBase base)) c.power.ram p pow
  · have geometry : (Crypto.Ed25519.FePow.RISCV64.multiplierRegion (powerBase base)).base =
      multiplyBase base := by simp only [Crypto.Ed25519.FePow.RISCV64.multiplierRegion, powerBase, multiplyBase, BitVec.add_assoc]; rfl
    exact regionRAM _ (geometry.symm ▸ c.multiply.ram) p mul
  · exact regionRAM (freezeRegion base) c.freeze.ram p freeze
  · exact regionRAM _ c.exponentRAM p exponent
  · exact regionRAM _ c.inputRAM p input
  · exact regionRAM _ c.stack.ram p stk
  · exact regionRAM _ c.outputRAM p out

theorem liftPoly {image : List (Array UInt8)} {base : Addr} {root : Addr} (c : Invocation root)
    {s out : CPU} {ops : List Op} {events : List (List Access)}
    (path : Replay image base s ops events out)
    (text : CallerText image base (byteLength image + 2) s)
    (rights : ScopedPermissions (borrow root c.cpu) s.mem)
    (even : base.toNat % 2 = 0) (packed : ∀ b ∈ image, ChunkPacked b)
    (valid : (image.all fun b => (decodeChunk b).any validPoly) = true)
    (decode : ∀ m n, DecodeProfile m → n < image.length → ChunkImageDecodeAt polyInstruction decodeChunk image m n) :
    BorrowedSailTrace (borrow root c.cpu).protected s events out := by
  have code : CodeGrants image base s :=
    ⟨even, (allPerm_true_iff ..).mpr (fun i fit => (allPerm_true_iff ..).mp text.exec i (by omega))⟩
  have place : ChunkCodePlacement image base s.mem := ⟨text.ram, text.exec, packed⟩
  have held (j : Nat) (fit : j < byteLength image + 2) :=
    rights.exec _ ((allPerm_true_iff ..).mp text.exec j fit)
  have owned := path.borrowed_accesses rights
  exact BorrowedSailTrace.fromPolyReplay path text.loaded code place held rights
    (fun e seen a present data => data_window_of_scope (owned e seen a present) (rootRAM c) data) valid decode

set_option maxRecDepth 12000 in
theorem serialMultiply {base : Addr} {c : Invocation base} {s : CPU} (aligned : base.toNat % 8 = 0)
    (x : Bool) (tail : FieldTail c (multiplyStage x) s)
    (text : CallerText encodeInstructions base 158 s)
    (rights : ScopedPermissions (borrow base c.cpu) s.mem) :
    ∃ out events, BorrowedSailTrace (borrow base c.cpu).protected
      (execute (multiplyStage x).code s) events out ∧ events.length ≤ 236 ∧
      Crypto.Ed25519.FeMul.RISCV64.Standard.Result (multiplyCaller aligned x tail) out ∧
      Replay Crypto.Ed25519.FeMul.RISCV64.instructions (multiplyBase base)
        (execute (multiplyStage x).code s) Crypto.Ed25519.FeMul.RISCV64.program events out ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (Crypto.Ed25519.FeMul.RISCV64.callScope
        (multiplyBase base) (execute (multiplyStage x).code s)) (memoryEvent a) := by
  let child := multiplyCaller aligned x tail
  let env : child.Environment := ⟨idleSchedule _, fun _ _ => idleEvent, fun _ _ => idleAllowed _⟩
  obtain ⟨out, events, _, ran, bound, result, owned⟩ :=
    Crypto.Ed25519.FeMul.RISCV64.Standard.scheduledMul child env
  have dispatch := (multiplyStage x).placement text c.even tail.pc
  have caller : CallerText Crypto.Ed25519.FeMul.RISCV64.instructions (multiplyBase base)
      (byteLength Crypto.Ed25519.FeMul.RISCV64.instructions + 2) child.cpu :=
    tail.multiply.segment dispatch (multiplyStage x).fragment rfl
  have permissions := rights.preserved (execute_perm (multiplyStage x).code s)
  have even : (multiplyBase base).toNat % 2 = 0 :=
    Crypto.Ed25519.PublicKey.RISCV64.forwardEven _ _ c.even (by decide)
  have resultTrace := liftPoly c (serial ran) caller permissions even
    (by unfold ChunkPacked; decide +kernel) Crypto.Ed25519.FeMul.RISCV64.sail_valid
    Crypto.Ed25519.FeMul.RISCV64.sail_decode
  exact ⟨out, events, resultTrace, bound, result, serial ran, owned⟩

set_option maxRecDepth 12000 in
theorem serialFreeze {base : Addr} {c : Invocation base} {s : CPU} (aligned : base.toNat % 8 = 0)
    (x : Bool) (tail : FieldTail c (freezeStage x) s)
    (text : CallerText encodeInstructions base 158 s)
    (rights : ScopedPermissions (borrow base c.cpu) s.mem) :
    ∃ out events, BorrowedSailTrace (borrow base c.cpu).protected
      (execute (freezeStage x).code s) events out ∧ events.length ≤ 56 ∧
      Crypto.Ed25519.Freeze.RISCV64.Standard.Result (freezeCaller aligned x tail) out ∧
      (∃ a b, Crypto.Ed25519.Freeze.RISCV64.Path (freezeBase base)
        (execute (freezeStage x).code s) a b ∧ events = a ++ b) ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (Crypto.Ed25519.Freeze.RISCV64.Standard.callScope
        (freezeBase base) (execute (freezeStage x).code s)) (memoryEvent a) := by
  let child := freezeCaller aligned x tail
  let env : child.Environment := ⟨idleSchedule _, fun _ _ => idleEvent, fun _ _ => idleAllowed _⟩
  obtain ⟨out, a, b, native, ran, bound, result, owned⟩ :=
    Crypto.Ed25519.Freeze.RISCV64.Standard.scheduledFreeze child env
  have dispatch := (freezeStage x).placement text c.even tail.pc
  have caller : CallerText Crypto.Ed25519.Freeze.riscvInstructions (freezeBase base)
      (byteLength Crypto.Ed25519.Freeze.riscvInstructions + 2) child.cpu :=
    tail.freeze.segment dispatch (freezeStage x).fragment rfl
  have permissions := rights.preserved (execute_perm (freezeStage x).code s)
  have even : (freezeBase base).toNat % 2 = 0 :=
    Crypto.Ed25519.PublicKey.RISCV64.forwardEven _ _ c.even (by decide)
  have decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
      (fit : n < Crypto.Ed25519.Freeze.riscvInstructions.length) :
      ChunkImageDecodeAt polyInstruction decodeChunk Crypto.Ed25519.Freeze.riscvInstructions m n := by
    apply ed25519FreezeDecode m profile n
    rw [show ed25519FreezeStarts = List.range Crypto.Ed25519.Freeze.riscvInstructions.length by decide +kernel]
    exact List.mem_range.mpr fit
  have resultTrace := liftPoly c (serial ran) caller permissions even
    (by unfold ChunkPacked; decide +kernel) (by decide +kernel) decode
  exact ⟨out, a ++ b, resultTrace, bound, result, ⟨a, b, native, rfl⟩, owned⟩

end Crypto.Ed25519.PointEncode.RISCV64
