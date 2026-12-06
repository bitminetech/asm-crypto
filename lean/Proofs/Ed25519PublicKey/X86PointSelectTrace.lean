import Proofs.Ed25519PublicKey.X86PointSelectLoop
import Proofs.Ed25519PublicKey.X86PointMulLatch
import Proofs.Ed25519PublicKey.X86LinkedReplay

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.SHA512Block.X86_64 (MachineSeedAccess)
open Crypto.BlsFpNeg.X86_64 (LocalForm)
open Crypto.X86_64.FieldReplay (Replay fetch_loaded)
open Crypto.SHA512Block.RISCV64 (wordOffset)

def observeScalarCode : List Instr → Cpu → List Event
  | [], _ => []
  | i :: tail, s => (s.rip, i, (localAccesses s i).getD []) :: observeScalarCode tail (step i s)

def selectEvents (pc sp : Val) (i : Fin 16) : List Event :=
  let addr := sp + wordOffset i.val
  [(pc, mulSelectWord[0]!, [⟨false, addr, 8⟩]),
    (pc + 4#64, mulSelectWord[1]!, [⟨false, addr + 128#64, 8⟩]),
    (pc + 12#64, mulSelectWord[2]!, []),
    (pc + 15#64, mulSelectWord[3]!, []),
    (pc + 18#64, mulSelectWord[4]!, []),
    (pc + 21#64, mulSelectWord[5]!, [⟨true, addr, 8⟩]),
    (pc + 25#64, mulSelectWord[6]!, []),
    (pc + 29#64, mulSelectWord[7]!, []),
    (pc + 36#64, mulSelectWord[8]!, [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem selectWord_observed (s : Cpu) (i : Fin 16) (live : s.ms = none)
    (cursor : s.regs.get .rcx = wordOffset i.val) :
    observeScalarCode mulSelectWord s = selectEvents s.rip (s.regs.get .rsp) i := by
  simp (config := {decide := true}) [observeScalarCode, selectEvents, mulSelectWord, selectLeft, selectRight,
    localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, live,
    Op.lockIllegal, Operand.isMem, wellFormed2, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setRip, Cpu.readMem, Cpu.writeMem, Cpu.setFlags, Ea.addr, Ea.offset, Scale.toVal,
    Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc, cursor]

theorem scalarAccessTrace {decoder image base authority s code}
    (place : MachineSeedAccess decoder image base authority s code) :
    Replay decoder image base authority s code (observeScalarCode code s) (run code s) := by
  induction place with
  | nil s => exact .nil s
  | @next s instr code head tail ih =>
    obtain ⟨⟨shape, decoded⟩, _⟩ := Option.isSome_iff_exists.mp head.allowedForm
    have form : LocalForm instr := .scalar ⟨shape, decoded⟩
    have fetch := fetch_loaded head.code head.site head.fits head.instruction
    simp only [observeScalarCode, head.reads, Option.getD_some, run, List.foldl_cons]
    exact .step head.live fetch form head.reads head.grants ih

set_option maxRecDepth 8192 in
theorem selectWord_replaysPublic {base authority s} (i : Fin 16) (live : s.ms = none)
    (cursor : s.regs.get .rcx = wordOffset i.val)
    (place : PointMulAccess base authority s mulSelectWord) :
    Crypto.X86_64.FieldReplay.Replay pointDecode pointMulImage base authority s mulSelectWord
      (selectEvents s.rip (s.regs.get .rsp) i) (run mulSelectWord s) := by
  rw [← selectWord_observed s i live cursor]
  exact scalarAccessTrace place

def selectorEvents (pc sp : Val) : (n : Nat) → n ≤ 16 → List Event
  | 0, _ => []
  | n + 1, bound => selectorEvents pc sp n (by omega) ++ selectEvents pc sp ⟨n, by omega⟩

set_option maxRecDepth 8192 in
theorem selectLoop_replaysPublic {windows base authority s pick}
    (ready : SelectLoopPlacement s pick)
    (place : ∀ i : Fin 16, PointMulAccess (imageBase windows base .pointMul) authority
      (selectPrefix s i.val) mulSelectWord) :
    LinkedReplay windows base authority s (selectorEvents s.rip (s.regs.get .rsp) 16 (by decide)) (selectPrefix s 16) := by
  have chain (n : Nat) (bound : n ≤ 16) : LinkedReplay windows base authority s
      (selectorEvents s.rip (s.regs.get .rsp) n bound) (selectPrefix s n) := by
    induction n with
    | zero => exact .nil _
    | succ n ih =>
      let i : Fin 16 := ⟨n, by omega⟩
      have mid := selectPrefix_effect s pick ready n (by omega)
      have native := selectWord_replaysPublic i mid.live mid.cursor (place i)
      have linked := LinkedReplay.fromScalar (routine := .pointMul) (fun _ => rfl) native
      have pc : (selectPrefix s n).rip = s.rip := by
        rw [mid.pc, if_pos (by omega : n < 16), BitVec.add_zero]
      rw [show (selectPrefix s i.val).rip = s.rip from pc, mid.stack] at linked
      exact (ih (by omega)).append linked
  exact chain 16 (by decide)

theorem mulLatch_replaysPublic {windows base authority s} (live : s.ms = none)
    (place : PointMulAccess (imageBase windows base .pointMul) authority s mulLatchCode) :
    LinkedReplay windows base authority s
      [(s.rip, mulLatchCode[0]!, []), (s.rip + 4#64, mulLatchCode[1]!, [])]
      (run mulLatchCode s) := by
  let decrement := Crypto.X25519.Invert.X86_64.decrement
  let branch : Instr := ⟨.jcc .ge (-107#64), 2⟩
  have nextPC : (step decrement s).rip = s.rip + 4#64 :=
    congrArg Cpu.rip (Crypto.X25519.Invert.X86_64.decrement_effect s live)
  have events : observeScalarCode mulLatchCode s =
      [(s.rip, mulLatchCode[0]!, []), (s.rip + 4#64, mulLatchCode[1]!, [])] := by
    change [(s.rip, decrement, (localAccesses s decrement).getD []),
        ((step decrement s).rip, branch, (localAccesses (step decrement s) branch).getD [])] =
      [(s.rip, decrement, []), (s.rip + 4#64, branch, [])]
    rw [nextPC]
    rfl
  rw [← events]
  exact LinkedReplay.fromScalar (routine := .pointMul) (fun _ => rfl) (scalarAccessTrace place)

end Crypto.Ed25519.PublicKey.X86_64
