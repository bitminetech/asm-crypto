import Proofs.Secp256k1PointAdd.RISCVExecute
import Proofs.Poly1305.RISCV64CallerFrame
import Proofs.Poly1305.RISCV64BlocksGrants

namespace Crypto.Secp256k1.PointAdd.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Poly1305.RISCV64 (Op execute scalar callerEnter callerLeave checkFragment
  caller_enter_execution caller_leave_execution reservedStack savedBase dataEvents dataEvents_append)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.X25519.Add.RISCV64 (execute_append)

set_option maxRecDepth 17000
set_option maxHeartbeats 7500000

private abbrev FrameSlot := Crypto.HMACSHA256.RISCV64.FrameSlot

private def frameWidth (slot : FrameSlot) : Nat := if slot.index < 8 then 2 else 4

private abbrev frameOffset (slot : FrameSlot) : Addr := BitVec.ofNat 64 (448 + 8 * slot.index)

private def pushSlots (width : FrameSlot → Nat) (slots : List FrameSlot) : List Op :=
  slots.map fun slot => scalar (.store .double slot.register 2#5 (frameOffset slot)) (width slot)

private def popSlots (width : FrameSlot → Nat) (slots : List FrameSlot) : List Op :=
  slots.map fun slot => scalar (.load .double slot.register 2#5 (frameOffset slot)) (width slot)

private abbrev frameSlots := Crypto.HMACSHA256.RISCV64.frameSlots

def enterCode : List Op := scalar (.addi 2#5 2#5 (-560#64)) 4 :: pushSlots frameWidth frameSlots

def leaveCode : List Op :=
  popSlots frameWidth frameSlots ++ [scalar (.addi 2#5 2#5 560#64) 4, scalar .ret 2]

private def dataView (s : CPU) : CPU := { s with pc := 0 }

private theorem dataView_same {s t : CPU} (h : dataView s = dataView t) :
    t = { s with pc := t.pc } := by
  cases s with
  | mk spc regs mem =>
    cases t with
    | mk tpc regsT memT =>
      change CPU.mk 0 regs mem = CPU.mk 0 regsT memT at h
      cases h
      rfl

private theorem spill_view (slots : List FrameSlot) (wa wb : FrameSlot → Nat) (s t : CPU)
    (same : dataView s = dataView t) :
    dataView (execute (pushSlots wa slots) s) = dataView (execute (pushSlots wb slots) t) := by
  induction slots generalizing s t with
  | nil => exact same
  | cons slot rest ih =>
    change dataView (execute (pushSlots wa rest) ((scalar (.store .double slot.register 2#5 (frameOffset slot)) (wa slot)).step s)) =
      dataView (execute (pushSlots wb rest) ((scalar (.store .double slot.register 2#5 (frameOffset slot)) (wb slot)).step t))
    apply ih
    conv => rhs; rw [dataView_same same]
    rfl

private theorem reload_view (slots : List FrameSlot) (wa wb : FrameSlot → Nat) (s t : CPU)
    (same : dataView s = dataView t) :
    dataView (execute (popSlots wa slots) s) = dataView (execute (popSlots wb slots) t) := by
  induction slots generalizing s t with
  | nil => exact same
  | cons slot rest ih =>
    change dataView (execute (popSlots wa rest) ((scalar (.load .double slot.register 2#5 (frameOffset slot)) (wa slot)).step s)) =
      dataView (execute (popSlots wb rest) ((scalar (.load .double slot.register 2#5 (frameOffset slot)) (wb slot)).step t))
    apply ih
    conv => rhs; rw [dataView_same same]
    rfl

private theorem spill_pc (slots : List FrameSlot) (width : FrameSlot → Nat) (s : CPU) :
    (execute (pushSlots width slots) s).pc = s.pc + BitVec.ofNat 64 ((slots.map width).sum) := by
  induction slots generalizing s with
  | nil => simp [pushSlots, execute]
  | cons slot rest ih =>
    change (execute (pushSlots width rest) ((scalar (.store .double slot.register 2#5 (frameOffset slot)) (width slot)).step s)).pc =
      s.pc + BitVec.ofNat 64 ((width slot) + (rest.map width).sum)
    rw [ih, BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl

private theorem run_cons (op : Op) (tail : List Op) (s : CPU) :
    execute (op :: tail) s = execute tail (op.step s) := rfl

private theorem enter_view (s : CPU) : dataView (execute enterCode s) = dataView (execute (callerEnter 448) s) := by
  have code : callerEnter 448 =
      scalar (.addi 2#5 2#5 (-560#64)) 2 :: pushSlots (fun _ => 2) frameSlots := by rfl
  rw [code, enterCode, run_cons, run_cons]
  exact spill_view _ _ _ _ _ rfl

theorem leave_code_effect (s : CPU) : execute leaveCode s = execute (callerLeave 448) s := by
  have code : callerLeave 448 =
      popSlots (fun _ => 2) frameSlots ++ [scalar (.addi 2#5 2#5 560#64) 2, scalar .ret 2] := by rfl
  rw [code, leaveCode, execute_append, execute_append]
  have same := reload_view frameSlots frameWidth (fun _ => 2) s s rfl
  have finishWide (left right : CPU) (equal : dataView left = dataView right) :
      execute [scalar (.addi 2#5 2#5 560#64) 4, scalar .ret 2] left =
        execute [scalar (.addi 2#5 2#5 560#64) 2, scalar .ret 2] right := by
    conv => rhs; rw [dataView_same equal]
    rfl
  exact finishWide _ _ same

def setup : List Op :=
  [Crypto.P256.PointLoad.RISCV64.moveArgument 9 12,
    scalar (.auipc 27 4096) 4, scalar (.addi 27 27 (BitVec.ofInt 64 (-0x3f2))) 4,
    scalar (.auipc 26 4096) 4, scalar (.addi 26 26 (BitVec.ofInt 64 (-0x2ea))) 4]

private theorem spill_data (slots : List FrameSlot) (s : CPU) :
    dataEvents (pushSlots frameWidth slots) s =
      slots.map (fun slot => Access.write (s.reg 2#5 + frameOffset slot) .double) := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih =>
    let op := scalar (.store .double slot.register 2#5 (frameOffset slot)) (frameWidth slot)
    change Access.write (s.reg 2#5 + frameOffset slot) .double ::
      dataEvents (pushSlots frameWidth rest) (op.step s) = _
    rw [ih]
    rfl

theorem open_data (s : CPU) :
    dataEvents (enterCode ++ setup) s =
      frameSlots.map (fun slot => Access.write (s.reg 2#5 - 560#64 + frameOffset slot) .double) := by
  rw [dataEvents_append]
  have noData (s : CPU) : dataEvents setup s = [] := rfl
  rw [noData, List.append_nil]
  change dataEvents (pushSlots frameWidth frameSlots) ((scalar (.addi 2#5 2#5 (-560#64)) 4).step s) = _
  rw [spill_data]
  have stack : ((scalar (.addi 2#5 2#5 (-560#64)) 4).step s).reg 2#5 = s.reg 2#5 - 560#64 := by
    change ((s.advance 4).put 2#5 (s.reg 2#5 + (-560#64))).reg 2#5 = _
    rw [Crypto.RISCV64.reg_put, if_neg (by decide : (2#5 : Reg) ≠ 0), if_pos rfl]
    rw [BitVec.sub_eq_add_neg]
  rw [stack]

private theorem reload_data (slots : List FrameSlot) (s : CPU)
    (kept : ∀ slot ∈ slots, slot.register ≠ 2#5) :
    dataEvents (popSlots frameWidth slots) s =
      slots.map (fun slot => Access.read (s.reg 2#5 + frameOffset slot) .double) := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih =>
    let op := scalar (.load .double slot.register 2#5 (frameOffset slot)) (frameWidth slot)
    have stack : (op.step s).reg 2#5 = s.reg 2#5 := by
      change ((s.advance (frameWidth slot)).put slot.register _).reg 2#5 = _
      rw [Crypto.RISCV64.reg_put, if_neg (by decide : (2#5 : Reg) ≠ 0),
        if_neg (Ne.symm (kept slot List.mem_cons_self)), Crypto.RISCV64.reg_advance]
    change Access.read (s.reg 2#5 + frameOffset slot) .double ::
      dataEvents (popSlots frameWidth rest) (op.step s) = _
    rw [ih _ (fun j present => kept j (List.mem_cons_of_mem _ present)), stack]
    rfl

theorem close_data (s : CPU) :
    dataEvents leaveCode s =
      frameSlots.map (fun slot => Access.read (s.reg 2#5 + frameOffset slot) .double) := by
  unfold leaveCode
  rw [dataEvents_append, reload_data _ _ (by decide +kernel)]
  rfl

def copyWord (dst src : Reg) (output input : Nat) (loadWidth storeWidth : Nat) : List Op :=
  [scalar (.load .double 5 src (BitVec.ofNat 64 input)) loadWidth,
    scalar (.store .double 5 dst (BitVec.ofNat 64 output)) storeWidth]

def firstCopies : List Op :=
  (List.range 12).flatMap (fun i => copyWord 2 10 (8 * i) (8 * i) 4 2)

def secondCopies : List Op :=
  (List.range 12).flatMap (fun i => copyWord 2 11 (96 + 8 * i) (8 * i) 4 2)

def inputCopies : List Op := firstCopies ++ secondCopies

def outputCopies : List Op :=
  (List.range 12).flatMap (fun i => copyWord 9 2 (8 * i) (192 + 8 * i) 2 4)

theorem frame_checked :
    checkFragment image 0 (enterCode ++ setup) = true ∧
      checkFragment image 58 inputCopies = true ∧
      checkFragment image 598 outputCopies = true ∧
      checkFragment image 670 leaveCode = true := by
  decide +kernel

def openFrame (s : CPU) : CPU := execute (enterCode ++ setup) s

structure Opened (s t : CPU) : Prop where
  pc : t.pc = s.pc + 58#64
  stack : t.reg 2 = s.reg 2 - 560#64
  output : t.reg 9 = s.reg 12
  input : t.reg 10 = s.reg 10
  second : t.reg 11 = s.reg 11
  pool : t.reg 27 = s.pc + 0xc38#64
  coefficient : t.reg 26 = s.pc + 0xd48#64
  memory : t.mem = writeWords s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 13

theorem open_frame_effect (s : CPU) : Opened s (openFrame s) := by
  let saved := execute enterCode s
  have save := caller_enter_execution s 448
  have view := enter_view s
  have registers : saved.regs = (s.put 2 (reservedStack s 448)).regs :=
    (congrArg CPU.regs view).trans save.1
  have savedPC : saved.pc = s.pc + 40#64 := by
    change (execute enterCode s).pc = _
    rw [enterCode, run_cons, spill_pc]
    change s.pc + 4#64 + 36#64 = _
    bv_omega
  have savedMemory : saved.mem = writeWords s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 13 :=
    (congrArg CPU.mem view).trans save.2.2
  have old (reg : Reg) (other : reg ≠ 2#5) : saved.reg reg = s.reg reg := by
    have same : saved.reg reg = (s.put 2 (reservedStack s 448)).reg reg := by
      unfold Crypto.RISCV64.CPU.reg
      rw [registers]
    rw [same]
    by_cases zero : reg = 0#5
    · subst reg
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · simp [Crypto.RISCV64.reg_put, zero, other]
  have stack : saved.reg 2#5 = s.reg 2 - 560#64 := by
    have same : saved.reg 2#5 = (s.put 2 (reservedStack s 448)).reg 2#5 := by
      unfold Crypto.RISCV64.CPU.reg
      rw [registers]
    rw [same]
    simp [reservedStack]
  have zero : saved.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero saved
  rw [openFrame, execute_append]
  change Opened s (execute setup saved)
  constructor <;> simp (config := {decide := true}) [setup, execute, scalar,
    Crypto.P256.PointLoad.RISCV64.moveArgument, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, zero, BitVec.add_assoc,
    savedPC, stack, old 12#5 (by decide), old 10#5 (by decide), old 11#5 (by decide), savedMemory]

end Crypto.Secp256k1.PointAdd.RISCV64
