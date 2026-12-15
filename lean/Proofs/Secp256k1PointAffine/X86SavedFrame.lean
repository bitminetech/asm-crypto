import Proofs.Secp256k1PointAffine.X86EnterPower
import Proofs.Poly1305.X86CallerFrame
import Proofs.P256ModMul.X86Serial

namespace Crypto.Secp256k1.PointAffine.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append storeImmediate store_immediate_effect)
open Crypto.HMACSHA256.X86_64 (saveRegister run_save_registers store64_outside
  releaseFrame release_step restoreSlot popInstruction pop_step)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModMul.X86_64 (writeLimbs)

set_option maxRecDepth 16500
set_option maxHeartbeats 5000000

def savedReg (i : Fin 3) : GPR := (#v[.rbx, .rbp, .r15] : Vector GPR 3)[i.val]

def savedBase (s : Cpu) : Val := s.regs.get .rsp - 24#64

def savedOffset (i : Fin 3) : Nat := 8 * (2 - i.val)

def pushedMemory (s : Cpu) (n : Nat) : Mem :=
  match n with
  | 0 => s.mem
  | i + 1 =>
    if valid : i < 3 then (pushedMemory s i).writeSize .q
      (savedBase s + BitVec.ofNat 64 (savedOffset ⟨i, valid⟩)) (s.regs.get (savedReg ⟨i, valid⟩))
    else pushedMemory s i

theorem frame_saved_memory (s : Cpu) :
    (saveSlots.foldl saveRegister s).mem = pushedMemory s 3 := by
  have base1 : savedBase s + 16#64 = s.regs.get .rsp - 8#64 := by
    simp only [savedBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have base2 : savedBase s + 8#64 = s.regs.get .rsp - 8#64 - 8#64 := by
    simp only [savedBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have base3 : savedBase s + 0#64 = s.regs.get .rsp - 8#64 - 8#64 - 8#64 := by
    simp only [savedBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  simp (config := {decide := true}) only [saveSlots, List.foldl_cons, List.foldl_nil, saveRegister,
    pushedMemory, dif_pos (by decide : 2 < 3), dif_pos (by decide : 1 < 3), dif_pos (by decide : 0 < 3),
    Regs.get_set_same, Regs.get_set_ne, savedOffset, savedReg]
  change _ = (s.mem.writeSize .q (savedBase s + 16#64) (s.regs.get .rbx)
    |>.writeSize .q (savedBase s + 8#64) (s.regs.get .rbp)
    |>.writeSize .q (savedBase s + 0#64) (s.regs.get .r15))
  rw [base1, base2, base3]

theorem frame_saved_outside (s : Cpu) (p : Val)
    (outside : 24 ≤ (p - savedBase s).toNat) : (pushedMemory s 3).read p = s.mem.read p := by
  have frame (n : Nat) : (pushedMemory s n).read p = s.mem.read p := by
    induction n with
    | zero => rfl
    | succ n ih =>
      unfold pushedMemory
      split
      next bound =>
        let i : Fin 3 := ⟨n, bound⟩
        have width : savedOffset i + 8 ≤ 24 := by dsimp [savedOffset]; omega
        rw [store64_outside, ih]
        rw [← BitVec.sub_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : savedOffset i < 2 ^ 64)]
        have limit := (p - savedBase s).isLt
        omega
      next _ => exact ih
  exact frame 3

private theorem slots_separate (i j : Fin 3) (diff : i ≠ j) (left : Fin 8) :
    8 ≤ (BitVec.ofNat 64 (savedOffset i + left.val) - BitVec.ofNat 64 (savedOffset j)).toNat := by
  have distinct : i.val ≠ j.val := fun e => diff (Fin.ext e)
  have li := i.isLt
  have lj := j.isLt
  have lb := left.isLt
  simp only [savedOffset, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem frame_saved_word (s : Cpu) (i : Fin 3) :
    (pushedMemory s 3).readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) = s.regs.get (savedReg i) := by
  have words (n : Nat) (written : i.val < n) :
      (pushedMemory s n).readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) = s.regs.get (savedReg i) := by
    induction n with
    | zero => omega
    | succ n ih =>
      unfold pushedMemory
      split
      next bound =>
        let j : Fin 3 := ⟨n, bound⟩
        by_cases same : i = j
        · subst i
          exact Crypto.X86_64.read64_write64 _ _ _
        · have diff : i.val ≠ n := fun eq => same (Fin.ext eq)
          refine (Mem.readN_congr _ _ _ 8 ?_).trans (ih (by omega))
          intro k hk
          apply store64_outside
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, Crypto.ARM64.Imported.bv_add_sub_add_left]
          exact slots_separate i j same ⟨k, hk⟩
      next _ => exact ih (by have := i.isLt; omega)
  exact words 3 i.isLt

def callerStack (s : Cpu) (bytes : Val) : Val := s.regs.get .rsp - 24#64 - bytes

def enteredCaller (s : Cpu) (bytes : Val) (len : Nat) : Cpu :=
  let saved := saveSlots.foldl saveRegister s
  { saved with
    regs := saved.regs.set .rsp (callerStack s bytes)
    flags := Flags.sub .q (saved.regs.get .rsp) bytes saved.flags
    rip := saved.rip + BitVec.ofNat 64 len }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem caller_enter_execution (s : Cpu) (size : Val) (len : Nat) (live : s.ms = none) :
    execute (saveSlots.map (fun (reg, width) => ⟨.push .q (.reg reg), width⟩) ++ [⟨.bin .sub .q (.reg .rsp) (.imm size), len⟩]) s = enteredCaller s size len := by
  let saved := saveSlots.foldl saveRegister s
  have savedLive : saved.ms = none := live
  have savedStack : saved.regs.get .rsp = s.regs.get .rsp - 24#64 := by
    simp only [saved, saveSlots, List.foldl_cons, List.foldl_nil, saveRegister, Regs.get_set_same, BitVec.sub_sub]
    rfl
  rw [execute_append]
  change step ⟨.bin .sub .q (.reg .rsp) (.imm size), len⟩
    (X86.run (saveSlots.map (fun (r, n) => ⟨.push .q (.reg r), n⟩)) s) = _
  rw [run_save_registers _ _ live, step_sub_reg_imm _ _ _ savedLive]
  have finalSP : saved.regs.get .rsp - size = callerStack s size := by rw [savedStack, callerStack]
  change { saved with regs := saved.regs.set .rsp _, flags := _, rip := _ } = enteredCaller s size len
  simp [enteredCaller, Cpu.getReg, Value.writeView_q, Flags.subResult, Value.trunc_q, finalSP, saved]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem entered_caller_state (s : Cpu) (bytes : Val) (len : Nat) :
    let out := enteredCaller s bytes len
    out.ms = s.ms ∧ out.rip = s.rip + (4#64 + BitVec.ofNat 64 len) ∧
      out.regs = s.regs.set .rsp (callerStack s bytes) ∧ out.mem = pushedMemory s 3 := by
  have memory := frame_saved_memory s
  have mem : (saveSlots.foldl saveRegister s).mem = pushedMemory s 3 := memory
  refine ⟨rfl, ?_, ?_, mem⟩
  · simp [enteredCaller, saveSlots, saveRegister, BitVec.add_assoc]
  · simp (config := {decide := true}) [enteredCaller, saveSlots, saveRegister, Regs.set_set_same]

def returnSlots := saveSlots.reverse

def returnCode (frame : Val) (len : Nat) : List Instr :=
  ⟨.bin .add .q (.reg .rsp) (.imm frame), len⟩ :: returnSlots.map popInstruction ++ [⟨.ret, 1⟩]

private theorem restored_slots (s : Cpu) (items : List (GPR × Nat)) (live : s.ms = none) :
    X86.run (items.map popInstruction) s = items.foldl restoreSlot s := by
  induction items generalizing s with
  | nil => rfl
  | cons item tail ih =>
    simp only [X86.run, List.map_cons, List.foldl_cons, pop_step _ _ live]
    exact ih _ live

def readyReturn (s : Cpu) (frame : Val) (len : Nat) : Cpu :=
  returnSlots.foldl restoreSlot (releaseFrame s frame len)

def restoredState (s : Cpu) (frame : Val) (len : Nat) : Cpu :=
  let before := readyReturn s frame len
  { before with
    regs := before.regs.set .rsp (before.regs.get .rsp + 8#64)
    rip := before.mem.readSize .q (before.regs.get .rsp) }

private theorem ret_step (s : Cpu) (live : s.ms = none)
    (canonicalTarget : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    X86.step ⟨.ret, 1⟩ s = { s with
      regs := s.regs.set .rsp (s.regs.get .rsp + 8#64)
      rip := s.mem.readSize .q (s.regs.get .rsp) } := by
  simp [X86.step, Cpu.stopped, live, Cpu.readMem, Cpu.setReg, Value.writeView, canonicalTarget]

theorem return_run (s : Cpu) (frame : Val) (len : Nat) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + frame + 24#64)) = true) :
    X86.run (returnCode frame len) s = restoredState s frame len := by
  have pops := restored_slots (releaseFrame s frame len) returnSlots live
  have split : X86.run (returnCode frame len) s =
      X86.step ⟨.ret, 1⟩ (X86.run (returnSlots.map popInstruction) (releaseFrame s frame len)) := by
    simp only [returnCode, List.cons_append, X86.run, List.foldl_append, List.foldl_cons,
      List.foldl_nil, release_step _ _ _ live]
  rw [split, pops]
  have stack : (readyReturn s frame len).regs.get .rsp = s.regs.get .rsp + frame + 24#64 := by
    simp (config := { decide := true }) [readyReturn, returnSlots, saveSlots, restoreSlot, releaseFrame, BitVec.add_assoc]
  have memory : (readyReturn s frame len).mem = s.mem := by
    simp [readyReturn, returnSlots, saveSlots, restoreSlot, releaseFrame]
  have retLive : (readyReturn s frame len).ms = none := by
    simp [readyReturn, returnSlots, saveSlots, restoreSlot, releaseFrame, live]
  have retTarget : canonical ((readyReturn s frame len).mem.readSize .q
      ((readyReturn s frame len).regs.get .rsp)) = true := by
    rw [memory, stack]
    exact target
  change X86.step ⟨.ret, 1⟩ (readyReturn s frame len) = _
  rw [ret_step _ retLive retTarget]
  rfl

def openFrame (s : Cpu) : Cpu := execute (enter ++ savePointers) s

structure Opened (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 21#64
  stack : t.regs.get .rsp = s.regs.get .rsp - 120#64
  output : t.regs.get .rbx = s.regs.get .rsi
  input : t.regs.get .rbp = s.regs.get .rdi
  pool : t.regs.get .r15 = s.rip + 0x658#64
  memory : t.mem = pushedMemory s 3
  live : t.ms = none

  r12 : t.regs.get .r12 = s.regs.get .r12
  r13 : t.regs.get .r13 = s.regs.get .r13
  r14 : t.regs.get .r14 = s.regs.get .r14

private theorem save_pointer_effect (s : Cpu) (live : s.ms = none) :
    execute savePointers s = { s with
      regs := ((s.regs.set .rbx (s.regs.get .rsi)).set .rbp (s.regs.get .rdi)).set .r15 (s.rip + 0x650#64)
      rip := s.rip + 13#64 } := by
  have pool (t : Cpu) (liveT : t.ms = none) :
      step ⟨.lea .q .r15 {ripRel := true, disp := 0x643#64}, 7⟩ t =
        withArgument t .r15 (t.rip + 7#64 + 0x643#64) 7 := by
    simp [withArgument, X86.step, Cpu.stopped, liveT, Op.lockIllegal, Cpu.setRip, Cpu.setReg,
      Ea.addr, Ea.offset, Value.writeView, Value.trunc, BitVec.add_assoc]
  simp (config := {decide := true}) only [savePointers, execute, List.foldl_cons, List.foldl_nil, move_state,
    pool, withArgument, live, Regs.get_set_ne, BitVec.add_assoc]
  rfl

theorem open_frame_effect (s : Cpu) (live : s.ms = none) : Opened s (openFrame s) := by
  let saved := enteredCaller s 96#64 4
  have savedState := entered_caller_state s 96#64 4
  have ready : saved.ms = none := savedState.1.trans live
  have frame : execute enter s = saved := caller_enter_execution s 96#64 4 live
  rw [openFrame, execute_append, frame, save_pointer_effect saved ready]
  have regs : saved.regs = s.regs.set .rsp (callerStack s 96#64) := savedState.2.2.1
  have atPointer : saved.rip = s.rip + 8#64 := savedState.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, savedState.2.2.2, ready, ?_, ?_, ?_⟩
  · change saved.rip + 13#64 = _
    rw [atPointer, BitVec.add_assoc]
    rfl
  · change (((saved.regs.set .rbx _).set .rbp _).set .r15 _).get .rsp = _
    rw [regs]
    simp (config := {decide := true}) [Regs.get_set_ne, callerStack, BitVec.sub_sub]
  · change (((saved.regs.set .rbx (saved.regs.get .rsi)).set .rbp _).set .r15 _).get .rbx = _
    rw [regs]
    simp (config := {decide := true}) [Regs.get_set_ne]
  · change (((saved.regs.set .rbx _).set .rbp (saved.regs.get .rdi)).set .r15 _).get .rbp = _
    rw [regs]
    simp (config := {decide := true}) [Regs.get_set_ne]
  · change (((saved.regs.set .rbx _).set .rbp _).set .r15 (saved.rip + 0x650#64)).get .r15 = _
    rw [Regs.get_set_same, atPointer, BitVec.add_assoc]
    rfl

  all_goals simp (config := {decide := true}) [regs, Regs.get_set_ne]

def ordinaryOne : Words := ⟨1, 0, 0, 0⟩

def seedFrame (s : Cpu) : Cpu := execute initializeOne s

structure Seeded (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 36#64
  registers : t.regs = s.regs
  memory : t.mem = writeLimbs s.mem (s.regs.get .rsp + 32#64) ordinaryOne
  live : t.ms = s.ms

theorem seed_frame_effect (s : Cpu) (live : s.ms = none) : Seeded s (seedFrame s) := by
  have shape : initializeOne = [storeImmediate .rsp 32 1 9, storeImmediate .rsp 40 0 9,
      storeImmediate .rsp 48 0 9, storeImmediate .rsp 56 0 9] := by decide +kernel
  constructor <;> simp (config := {decide := true}) [seedFrame, shape, execute, store_immediate_effect, live,
    writeLimbs, ordinaryOne, BitVec.add_assoc]

def closeFrame (s : Cpu) : Cpu := execute leave s

structure Closed (s t : Cpu) : Prop where
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp + 120#64)
  stack : t.regs.get .rsp = s.regs.get .rsp + 128#64
  registers : ∀ i : Fin 3, t.regs.get (savedReg i) =
    s.mem.readSize .q (s.regs.get .rsp + 96#64 + BitVec.ofNat 64 (8 * (2 - i.val)))
  memory : t.mem = s.mem
  live : t.ms = s.ms

  r12 : t.regs.get .r12 = s.regs.get .r12
  r13 : t.regs.get .r13 = s.regs.get .r13
  r14 : t.regs.get .r14 = s.regs.get .r14
  status : t.regs.get .rax = s.regs.get .rax

theorem close_frame_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + 120#64)) = true) : Closed s (closeFrame s) := by
  change Closed s (X86.run (returnCode 96#64 4) s)
  rw [return_run _ _ _ live (by simpa [BitVec.add_assoc] using target)]
  constructor <;> try (intro i; fin_cases i)
  all_goals simp (config := {decide := true}) [restoredState, readyReturn, returnSlots, saveSlots,
    restoreSlot, releaseFrame, Regs.get_set_ne, savedReg, BitVec.add_assoc] <;> rfl

end Crypto.Secp256k1.PointAffine.X86_64
