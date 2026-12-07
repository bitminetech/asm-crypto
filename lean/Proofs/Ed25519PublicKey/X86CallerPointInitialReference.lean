import Proofs.Ed25519PublicKey.X86CallerPointLiterals
import Proofs.Ed25519PublicKey.X86CallerPointEntryFrame
import Proofs.Ed25519PublicKey.X86PublicPointAdmission
import Proofs.Ed25519PublicKey.X86NeutralPoint

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64 (scalarByte)
open Crypto.Poly1305.X86_64 (callerStack)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_memory frame_saved_outside)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.SHA512Block.X86_64 (MachineSeedPath)
open Crypto.ARM64.Imported (address_delta address_reconstruct)
open Crypto.X86_64 (byteView)

set_option maxRecDepth 8192

private theorem pointSnapshotDisjoint {s auth base} (entry : PointMulEntryMemory base auth s)
    (stack : (mulPointerReady s).regs.get .rsp = callerStack s 392#64)
    (source : (mulPointerReady s).regs.get .rdx = s.regs.get .rdx)
    (readonly : ∀ j < 128, ¬auth.writable (s.regs.get .rdx + BitVec.ofNat 64 j)) :
    SnapshotSourceDisjoint (mulPointerReady s) .rdx 256 16 := by
  intro i j
  have hi := i.isLt
  have hj := j.isLt
  rw [stack, source, BitVec.add_assoc, ← BitVec.ofNat_add]
  let p := s.regs.get .rdx + BitVec.ofNat 64 (8 * i.val + j.val)
  let start := callerStack s 392#64 + BitVec.ofNat 64 256
  let n := (p - start).toNat
  change 8 * i.val ≤ n
  by_contra! below
  have rebuilt : start + BitVec.ofNat 64 n = p := address_reconstruct start p
  have atStack : callerStack s 392#64 + BitVec.ofNat 64 (256 + n) = p := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact rebuilt
  apply readonly (8 * i.val + j.val) (by omega)
  change auth.writable p
  rw [← atStack]
  exact (entry.writes (256 + n) (by omega)).2

private theorem pointInitial_scalar {base auth s scalar} (memory : PointMulEntryMemory base auth s)
    (source : s.regs.get .rsi = s.regs.get .rsp + 8#64)
    (bytes : ∀ j : Fin 32, s.mem.read (s.regs.get .rsi + BitVec.ofNat 64 j.val) = scalarByte scalar j.val) :
    ∀ j : Fin 32, (mulEntered s).mem.read ((mulEntered s).regs.get .rbp + BitVec.ofNat 64 j.val) =
      scalarByte scalar j.val := by
  intro j
  have frame := callerPointEntry_frame s memory.live
  let p := s.regs.get .rsi + BitVec.ofNat 64 j.val
  have callerPlace : p = callerStack s 392#64 + BitVec.ofNat 64 (448 + j.val) := by
    dsimp only [p]
    have starts : s.regs.get .rsp + 8#64 = callerStack s 392#64 + BitVec.ofNat 64 448 := by
      simp only [callerStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [source, starts, BitVec.add_assoc, ← BitVec.ofNat_add]
  have apart : 384 ≤ (p - callerStack s 392#64).toNat := by
    rw [callerPlace, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    omega
  have savedPlace : p = savedBase s + BitVec.ofNat 64 (56 + j.val) := by
    dsimp only [p]
    have starts : s.regs.get .rsp + 8#64 = savedBase s + BitVec.ofNat 64 56 := by
      simp only [savedBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [source, starts, BitVec.add_assoc, ← BitVec.ofNat_add]
  have outer : 48 ≤ (p - savedBase s).toNat := by
    rw [savedPlace, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    omega
  rw [frame.scalar]
  calc
    (mulEntered s).mem.read p = (mulSaved s).mem.read p := congrArg Prod.snd (Option.some.inj (frame.cell p apart))
    _ = s.mem.read p := by
      rw [pointMul_savedMem s memory.live, ← frame_saved_memory .entry s]
      exact frame_saved_outside .entry s p outer
    _ = scalarByte scalar j.val := bytes j

private theorem keptBaseWords (s : Cpu) (live : (mulBaseSaved s).ms = none) :
    let p := (mulBaseSaved s).regs.get .rsp + 256#64
    pointAt (mulEntered s) p = pointAt (mulBaseSaved s) p := by
  let p := (mulBaseSaved s).regs.get .rsp + 256#64
  let copied := mulBaseSaved s
  have state := neutralPrefix_effect copied 16 live
  have index := mulIndex_effect (mulNeutral s) state.2.2
  have shape : byteView (mulEntered s).mem =
      writeWords (byteView copied.mem) (copied.regs.get .rsp) neutralWordValue 16 := by
    rw [show (mulEntered s).mem = (mulNeutral s).mem from index.1]
    exact state.1
  apply pointAt_byteEquality
  intro j fit
  have apart : 8 * 16 ≤ (p + BitVec.ofNat 64 j - copied.regs.get .rsp).toNat := by
    change _ ≤ (copied.regs.get .rsp + 256#64 + BitVec.ofNat 64 j - copied.regs.get .rsp).toNat
    rw [BitVec.add_assoc, address_delta, ← show BitVec.ofNat 64 256 = 256#64 from rfl,
      ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have same : (byteView (mulEntered s).mem).cells (p + BitVec.ofNat 64 j) =
      (byteView copied.mem).cells (p + BitVec.ofNat 64 j) := by
    rw [shape]
    exact writeWords_outside _ _ _ 16 _ apart
  exact congrArg Prod.snd (Option.some.inj same)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 14000000 in
theorem callerPointInitial_reference {windows root auth s scalar}
    (memory : PointMulCallerMemory windows root auth s)
    (table : BasePointLoaded s (s.regs.get .rdx))
    (readonly : ∀ j < 128, ¬auth.writable (s.regs.get .rdx + BitVec.ofNat 64 j))
    (coefficient : PointCoefficientLiteral auth (imageBase windows root .pointAdd + 3840#64) s)
    (scalarPtr : s.regs.get .rsi = s.regs.get .rsp + 8#64)
    (bytes : ∀ j : Fin 32, s.mem.read (s.regs.get .rsi + BitVec.ofNat 64 j.val) = scalarByte scalar j.val) :
    CallerPointLoopInputs windows root auth (mulEntered s) basePoint scalar := by
  let initial := pointMulEntry_fromMemory memory.entry
  let entered := mulEntered s
  let pointers := mulPointerReady s
  let copied := mulBaseSaved s
  have ranSave := mulSavedControl s memory.entry.live
  have ranPtr := mulPointersControl (mulSaved s) ranSave.2.2.2.2
  have source : pointers.regs.get .rdx = s.regs.get .rdx := ranPtr.2.2.2.1.trans ranSave.2.2.2.1
  have stack : pointers.regs.get .rsp = callerStack s 392#64 := ranPtr.2.1.trans ranSave.2.1
  have prelude : LinkedPath windows root auth s pointers := by
    apply LinkedPath.fromScalar (routine := .pointMul) (fun _ => rfl)
    exact (MachineSeedPath.fragment initial.save).trans (MachineSeedPath.fragment initial.pointers)
  have path : LinkedPath windows root auth s entered :=
    LinkedPath.fromScalar (routine := .pointMul) (fun _ => rfl) initial.path
  have copiedLiteral := table.follow readonly prelude
  have snapshot := snapshotPoint_copies pointers .rdx 256 ranPtr.2.2.2.2 (by decide)
    (pointSnapshotDisjoint memory.entry stack source readonly)
  have copiedActs := snapshotWords_keepsRegister pointers .rdx 256 ranPtr.2.2.2.2 .rsp (by decide) 16
  have copiedStack : copied.regs.get .rsp = callerStack s 392#64 := copiedActs.1.trans stack
  have copiedValue : pointAt copied (copied.regs.get .rsp + 256#64) = linkedBasePoint := by
    rw [show copied.regs.get .rsp = pointers.regs.get .rsp from copiedActs.1,
      show pointAt copied (pointers.regs.get .rsp + 256#64) = _ from snapshot, source]
    exact baseLiteral_value copiedLiteral
  have point : (pointAt entered (entered.regs.get .rsp + 256#64)).point = basePoint := by
    rw [show entered.regs.get .rsp = _ from initial.stack, ← copiedStack,
      keptBaseWords s copiedActs.2, copiedValue, linkedBasePoint_correct]
  have neutralLive : (mulNeutral s).ms = none := (neutralPrefix_effect copied 16 copiedActs.2).2.2
  have regs := callerPointEntry_frame s memory.entry.live
  have rbp : entered.regs.get .rbp = pointRoundStackFloor entered + 1168#64 := by
    rw [show entered.regs.get .rbp = _ from regs.scalar, scalarPtr, pointRoundStackFloor, initial.stack, callerStack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  exact ⟨⟨initial.pc, initial.live, initial.counter⟩, memory.images.follow path, memory.frame,
    regs.scalar.symm ▸ memory.scalar, memory.coefficient, coefficient.follow path,
    mulEntered_initial s basePoint scalar copiedActs.2 neutralLive, point, rbp,
    pointInitial_scalar memory.entry scalarPtr bytes⟩

end Crypto.Ed25519.PublicKey.X86_64
