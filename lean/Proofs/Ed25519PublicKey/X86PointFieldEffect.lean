import Proofs.SHA512Block.X86SeedDirectCall
import Proofs.Ed25519PublicKey.X86PointCoreReplay
import Proofs.Ed25519PublicKey.X86FieldResults

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation PointCall DataArg)
open Crypto.Poly1305.X86_64 (move_effect)
open Crypto.SHA512Block.X86_64 (seedCall SeedCallPlacement)
open Crypto.HMACSHA256.X86_64 (direct_call)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells)

def fieldArgument (slot : DataArg) (s : Cpu) : Val :=
  match slot with
  | .stack n => s.regs.get .rsp + BitVec.ofNat 64 n
  | .result n => s.regs.get .rbx + BitVec.ofNat 64 n

def argumentReg (i : Fin 3) : GPR := if i.val = 0 then .rdi else if i.val = 1 then .rsi else .rdx

theorem address_effect (s : Cpu) (slot : DataArg) (i : Fin 3) (live : s.ms = none) :
    let instr := prepareAddress slot (argumentReg i)
    step instr s = {s with
      regs := s.regs.set (argumentReg i) (fieldArgument slot s)
      rip := s.rip + BitVec.ofNat 64 instr.len} := by
  cases slot with
  | stack n =>
    dsimp only
    rw [prepareAddress, step_lea _ _ _ live rfl]
    simp [fieldArgument, Value.writeView_q, Ea.offset]
  | result n =>
    cases n with
    | zero => simpa [prepareAddress, fieldArgument] using move_effect s (argumentReg i) .rbx live
    | succ n =>
      dsimp only
      rw [prepareAddress] <;> try omega
      rw [step_lea _ _ _ live rfl] <;> simp [fieldArgument, Value.writeView_q, Ea.offset]

def rightArgument (call : PointCall) (s : Cpu) : Val :=
  match call.right with
  | .data arg => fieldArgument arg s
  | .twiceCoefficient =>
    s.rip + BitVec.ofNat 64 (prepareAddress call.destination .rdi).len +
      BitVec.ofNat 64 (prepareAddress call.left .rsi).len + 7#64 + 0xcce#64

def rightMove (call : PointCall) : Instr :=
  match call.right with
  | .data arg => prepareAddress arg .rdx
  | .twiceCoefficient => ⟨.lea .q .rdx {ripRel := true, disp := 0xcce#64}, 7⟩

theorem rightEffect (call : PointCall) (s : Cpu) (live : s.ms = none) :
    step (rightMove call) s = {s with
      regs := s.regs.set .rdx (match call.right with
        | .data arg => fieldArgument arg s
        | .twiceCoefficient => s.rip + 7#64 + 0xcce#64),
      rip := s.rip + BitVec.ofNat 64 (rightMove call).len} := by
  cases hr : call.right with
  | data arg =>
    unfold rightMove
    rw [hr]
    exact address_effect s arg 2 live
  | twiceCoefficient =>
    unfold rightMove
    rw [hr, step_lea _ _ _ live rfl]
    simp [Value.writeView_q, Ea.offset]

structure PointArgsView (call : PointCall) (s out : Cpu) : Prop where
  dst : out.regs.get .rdi = fieldArgument call.destination s
  left : out.regs.get .rsi = fieldArgument call.left s
  right : out.regs.get .rdx = rightArgument call s
  stack : out.regs.get .rsp = s.regs.get .rsp
  result : out.regs.get .rbx = s.regs.get .rbx
  memory : out.mem = s.mem

set_option maxHeartbeats 3500000 in
theorem pointArgs_effect (call : PointCall) (s : Cpu) (live : s.ms = none) :
    PointArgsView call s (run (pointArgs call) s) := by
  let a := step (prepareAddress call.destination .rdi) s
  let b := step (prepareAddress call.left .rsi) a
  have aShape := address_effect s call.destination 0 live
  have aLive : a.ms = none := (congrArg Cpu.ms aShape).trans live
  have bShape := address_effect a call.left 1 aLive
  have bLive : b.ms = none := (congrArg Cpu.ms bShape).trans aLive
  have cShape := rightEffect call b bLive
  change PointArgsView call s (step (rightMove call) b)
  rw [cShape, show b = _ from bShape, show a = _ from aShape]
  cases hr : call.right <;> constructor <;>
    simp (config := {decide := true}) [argumentReg, rightArgument, hr, fieldArgument, Regs.get_set_ne,
      Regs.get_set_same, BitVec.add_assoc] at *

structure PointCallInputView (call : PointCall) (s called : Cpu) : Prop where
  dst : called.regs.get .rdi = fieldArgument call.destination s
  left : called.regs.get .rsi = fieldArgument call.left s
  right : called.regs.get .rdx = rightArgument call s
  stack : called.regs.get .rsp = s.regs.get .rsp - 8#64
  result : called.regs.get .rbx = s.regs.get .rbx
  memory : called.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64)
    ((s.rip + BitVec.ofNat 64 (prepareAddress call.destination .rdi).len +
      BitVec.ofNat 64 (prepareAddress call.left .rsi).len + BitVec.ofNat 64 (rightMove call).len) + 5#64)

theorem pointArgs_pc (call : PointCall) (s : Cpu) (live : s.ms = none) :
    (run (pointArgs call) s).rip =
      s.rip + BitVec.ofNat 64 (prepareAddress call.destination .rdi).len +
        BitVec.ofNat 64 (prepareAddress call.left .rsi).len + BitVec.ofNat 64 (rightMove call).len := by
  let a := step (prepareAddress call.destination .rdi) s
  let b := step (prepareAddress call.left .rsi) a
  have aShape := address_effect s call.destination 0 live
  have aLive : a.ms = none := (congrArg Cpu.ms aShape).trans live
  have bShape := address_effect a call.left 1 aLive
  have bLive : b.ms = none := (congrArg Cpu.ms bShape).trans aLive
  have cShape := rightEffect call b bLive
  change (step (rightMove call) b).rip = _
  rw [cShape, show b = _ from bShape, show a = _ from aShape]
  rfl

attribute [local irreducible] run

set_option maxRecDepth 8192 in
theorem pointCalled_fromBranch {op i base authority s} (entry : s.ms = none)
    (branch : SeedCallPlacement (pointImage op) base authority (fieldCallSiteCpu op i s)
      (callSite op i) (callDelta op i)) :
    PointCallInputView (callAt op i) s (fieldCalled op i s) := by
  let site := fieldCallSiteCpu op i s
  have actual := direct_call site (callDelta op i) branch.live branch.canonical
  have args := pointArgs_effect (callAt op i) s entry
  have pci := pointArgs_pc (callAt op i) s entry
  unfold fieldCalled
  rw [show step (seedCall (callDelta op i)) site = _ from actual]
  constructor <;> simp (config := {decide := true}) [Cpu.push, Cpu.setRip, Cpu.setReg, Cpu.writeMem,
    Regs.get_set_ne, Regs.get_set_same, site, fieldCallSiteCpu] <;>
    first | exact args.dst | exact args.left | exact args.right | exact args.result | exact args.stack |
      rw [args.memory, args.stack, pci]

theorem pointCalled_effect {op i base authority s} (entry : s.ms = none)
    (place : PointCallAccess op i base authority s) :
    PointCallInputView (callAt op i) s (fieldCalled op i s) :=
  pointCalled_fromBranch entry place.branch

theorem fieldAt_agrees (s out : Cpu) (p : Val)
    (same : ∀ j : Fin 32, (byteView out.mem).cells (p + BitVec.ofNat 64 j.val) =
      (byteView s.mem).cells (p + BitVec.ofNat 64 j.val)) :
    fieldAt out p = fieldAt s p := by
  have word (off : Nat) (bound : off ≤ 24) :
      out.mem.readSize .q (p + BitVec.ofNat 64 off) = s.mem.readSize .q (p + BitVec.ofNat 64 off) := by
    rw [byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same ⟨off + j.val, by omega⟩
  have low : out.mem.readSize .q p = s.mem.readSize .q p := by simpa using word 0 (by decide)
  have a : out.mem.readSize .q (p + 8#64) = s.mem.readSize .q (p + 8#64) := word 8 (by decide)
  have b : out.mem.readSize .q (p + 16#64) = s.mem.readSize .q (p + 16#64) := word 16 (by decide)
  have c : out.mem.readSize .q (p + 24#64) = s.mem.readSize .q (p + 24#64) := word 24 (by decide)
  unfold fieldAt memoryWords
  change (⟨out.mem.readSize .q p, out.mem.readSize .q (p + 8#64),
    out.mem.readSize .q (p + 16#64), out.mem.readSize .q (p + 24#64)⟩ : Crypto.X25519.Add.Words).bytes =
    (⟨s.mem.readSize .q p, s.mem.readSize .q (p + 8#64),
    s.mem.readSize .q (p + 16#64), s.mem.readSize .q (p + 24#64)⟩ : Crypto.X25519.Add.Words).bytes
  rw [low, a, b, c]

structure PointOperandAccess (call : PointCall) (s called : Cpu) : Prop where
  running : s.ms = none
  ret : FieldReturn called
  left : ∀ j : Fin 32, 8 ≤ (fieldArgument call.left s + BitVec.ofNat 64 j.val - (s.regs.get .rsp - 8#64)).toNat
  right : ∀ j : Fin 32, 8 ≤ (rightArgument call s + BitVec.ofNat 64 j.val - (s.regs.get .rsp - 8#64)).toNat

structure PointFieldView (call : PointCall) (s out : Cpu) : Prop where
  value : fieldReference call.operation (fieldAt s (fieldArgument call.left s)) (fieldAt s (rightArgument call s))
    (fieldAt out (fieldArgument call.destination s))
  stack : out.regs.get .rsp = s.regs.get .rsp
  result : out.regs.get .rbx = s.regs.get .rbx
  outside : ∀ p, 32 ≤ (p - fieldArgument call.destination s).toNat →
    8 ≤ (p - (s.regs.get .rsp - 8#64)).toNat →
    (call.operation = .mul → 64 ≤ (p - (s.regs.get .rsp - 80#64)).toNat) →
    (byteView out.mem).cells p = (byteView s.mem).cells p

theorem field_result {op base authority s} (place : FieldPlacement op base authority s) (ret : FieldReturn s) :
    FieldResult op s (Crypto.ChaCha20.X86_64.execute (fieldOperations op) s) := by
  cases op
  · exact fieldAdd_result s place.live ret
  · exact fieldSub_result s place.live ret
  · exact fieldMul_result place

private theorem writtenFrame (m : Mem) (p value addr : Val) (outside : 8 ≤ (addr - p).toNat) :
    (byteView (m.writeSize .q p value)).cells addr = (byteView m).cells addr := by
  rw [byteView_write64]
  simpa [writeWords] using writeWords_outside (byteView m) p (fun _ => value) 1 addr outside

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem pointField_result {op i base authority s} (place : PointCallAccess op i base authority s)
    (read : PointOperandAccess (callAt op i) s (fieldCalled op i s)) :
    PointFieldView (callAt op i) s (fieldCallReturned op i s) := by
  let call := callAt op i
  let mid := fieldCalled op i s
  have args := pointCalled_effect read.running place
  have ran := field_result place.field read.ret
  have same (p : Val) (outside : 8 ≤ (p - (s.regs.get .rsp - 8#64)).toNat) :
      (byteView mid.mem).cells p = (byteView s.mem).cells p := by
    rw [show mid.mem = _ from args.memory]
    exact writtenFrame _ _ _ _ outside
  have left := fieldAt_agrees s mid (fieldArgument call.left s) (fun j => same _ (read.left j))
  have right := fieldAt_agrees s mid (rightArgument call s) (fun j => same _ (read.right j))
  refine ⟨?_, ?_, (ran.regs ⟨0, by decide⟩).trans args.result, ?_⟩
  · have value := ran.reference
    change fieldReference call.operation (fieldAt mid (mid.regs.get .rsi)) (fieldAt mid (mid.regs.get .rdx))
      (fieldAt (fieldCallReturned op i s) (mid.regs.get .rdi)) at value
    rw [show mid.regs.get .rdi = _ from args.dst, show mid.regs.get .rsi = _ from args.left,
      show mid.regs.get .rdx = _ from args.right, left, right] at value
    exact value
  · have stack : (fieldCallReturned op i s).regs.get .rsp = mid.regs.get .rsp + 8#64 := ran.stack
    rw [stack, args.stack, BitVec.sub_add_cancel]
  · intro p apart link scratch
    have keeps := ran.outside p (by rw [show mid.regs.get .rdi = _ from args.dst]; exact apart)
      (fun mul => by
        unfold Crypto.X25519.Mul.X86_64.stackBase
        rw [show mid.regs.get .rsp = _ from args.stack, BitVec.sub_sub]
        exact scratch mul)
    exact keeps.trans (same p link)

end Crypto.Ed25519.PublicKey.X86_64
