import Proofs.BlsFp2SignBit.X86StandardFragments
import Proofs.HMACSHA256.X86FrameTrace

namespace Crypto.BlsFp2SignBit.X86_64.StandardCall

open X86
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event dataAccesses operandAccess)
open Crypto.HMACSHA256.X86_64 (staticEvents rangeEvents rangeAddresses localAccesses frameReturnEvents frame_return_events)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append loadWord saveWord load_word_effect save_word_effect)

def foldEvents : Nat → Val → Val → List Event
  | 0, _, _ => []
  | n + 1, ip, address => staticEvents ip foldWord [[⟨false, address, 8⟩], []] ++ foldEvents n (ip + 7#64) (address + 8#64)

private theorem one_fold (s : Cpu) (live : s.ms = none) :
    observations foldWord s = staticEvents s.rip foldWord [[⟨false, s.regs.get .rcx, 8⟩], []] := by
  have first (t : Cpu) :
      localAccesses t (⟨.bin .or .q (.reg .rax) (.mem (fromReg .rcx)), 3⟩ : Instr) =
        some [⟨false, t.regs.get .rcx, 8⟩] := by
    simp [localAccesses, dataAccesses, operandAccess, fromReg, Ea.addr, Ea.offset, Size.bytes]
  have ip : (step ⟨.bin .or .q (.reg .rax) (.mem (fromReg .rcx)), 3⟩ s).rip = s.rip + 3#64 := by
    rw [step_or_reg_op .q .rax false (.mem (fromReg .rcx)) (show Live s from live) rfl]
  simp only [foldWord, observations, rangeEvents, first, Option.getD_some, ip, staticEvents, rangeAddresses,
    List.zip_cons_cons, List.zip_nil_left]
  rfl

private theorem repeated (n : Nat) (s : Cpu) (live : s.ms = none) :
    observations (List.replicate n foldWord).flatten s = foldEvents n s.rip (s.regs.get .rcx) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, observations_append, one_fold _ live,
      ih _ (by rw [fold_effect _ live]; exact live), fold_effect _ live]
    simp (config := {decide := true}) only [foldEvents, Regs.get_set_same]

private theorem init_observations (s : Cpu) (live : s.ms = none) :
    observations scanInit s = staticEvents s.rip scanInit [[], []] := by
  simp only [scanInit, observations, rangeEvents, staticEvents, rangeAddresses, List.zip_cons_cons, List.zip_nil_left,
    lea_from _ _ _ _ _ live]
  rfl

theorem scan_observations (s : Cpu) (live : s.ms = none) :
    observations scanCode s =
      staticEvents s.rip scanInit [[], []] ++ foldEvents 6 (s.rip + 6#64) (s.regs.get .rbp + 48#64) := by
  rw [scanCode, observations_append, init_observations _ live, repeated _ _ (by rw [start_effect _ live]; exact live),
    start_effect _ live]
  simp (config := {decide := true}) only [Regs.get_set_ne, Regs.get_set_same]

def emitAccesses (sp output : Val) : List (List DataAccess) := [[], [⟨false, sp, 8⟩], [], [⟨true, output, 8⟩], []]

set_option maxRecDepth 13000 in
theorem emit_observations (s : Cpu) (live : s.ms = none) :
    observations emitCode s = staticEvents s.rip emitCode (emitAccesses (s.regs.get .rsp) (s.regs.get .rbx)) := by
  have read (t : Cpu) : localAccesses t (loadWord .rax .rsp 0 4) = some [⟨false, t.regs.get .rsp, 8⟩] := by
    simp [loadWord, localAccesses, dataAccesses, operandAccess, fromReg, Ea.addr, Ea.offset, Size.bytes]
  have write (t : Cpu) : localAccesses t (saveWord .rbx 0 .rax 3) = some [⟨true, t.regs.get .rbx, 8⟩] := by
    simp [saveWord, localAccesses, dataAccesses, operandAccess, fromReg, Ea.addr, Ea.offset, Size.bytes]
  let testOp : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  let choice : Instr := ⟨.cmov .e .q .rax (.reg .r12), 4⟩
  let checked := step testOp s
  let loaded := step (loadWord .rax .rsp 0 4) checked
  let chosen := step choice loaded
  let stored := step (saveWord .rbx 0 .rax 3) chosen
  let mark : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  have noMark (t : Cpu) : localAccesses t mark = some [] := rfl
  have noTest (t : Cpu) : localAccesses t testOp = some [] := rfl
  have noChoice (t : Cpu) : localAccesses t choice = some [] := rfl
  have test := step_test_reg_reg (s := s) (len := 3) .q .rax .rax (show Live s from live)
  have testIP : checked.rip = s.rip + 3#64 := congrArg Cpu.rip test
  have testSP : checked.regs.get .rsp = s.regs.get .rsp := by
    unfold checked testOp
    rw [test]
  have testOut : checked.regs.get .rbx = s.regs.get .rbx := by
    unfold checked testOp
    rw [test]
  have testLive : checked.ms = none := (congrArg Cpu.ms test).trans live
  have load := load_word_effect checked .rax .rsp 0 4 testLive
  have loadIP : loaded.rip = checked.rip + 4#64 := congrArg Cpu.rip load
  have loadOut : loaded.regs.get .rbx = checked.regs.get .rbx :=
    (congrArg (fun t : Cpu => t.regs.get .rbx) load).trans (Regs.get_set_ne _ .rax .rbx _ (by decide))
  have loadLive : loaded.ms = none := (congrArg Cpu.ms load).trans testLive
  have select := cmove_effect loaded loadLive
  have choiceIP : chosen.rip = loaded.rip + 4#64 := congrArg Cpu.rip select
  have choiceOut : chosen.regs.get .rbx = loaded.regs.get .rbx :=
    (congrArg (fun t : Cpu => t.regs.get .rbx) select).trans (Regs.get_set_ne _ .rax .rbx _ (by decide))
  have choiceLive : chosen.ms = none := (congrArg Cpu.ms select).trans loadLive
  have save := save_word_effect chosen .rbx 0 .rax 3 choiceLive
  have saveIP : stored.rip = chosen.rip + 3#64 := congrArg Cpu.rip save
  change [(s.rip, testOp, (localAccesses s testOp).getD []),
    (checked.rip, loadWord .rax .rsp 0 4, (localAccesses checked (loadWord .rax .rsp 0 4)).getD []),
    (loaded.rip, choice, (localAccesses loaded choice).getD []),
    (chosen.rip, saveWord .rbx 0 .rax 3, (localAccesses chosen (saveWord .rbx 0 .rax 3)).getD []),
    (stored.rip, mark, (localAccesses stored mark).getD [])] = _
  rw [noTest, read, noChoice, write, noMark, testSP, choiceOut, loadOut, testOut, saveIP, choiceIP, loadIP, testIP]
  simp only [staticEvents, emitCode, emitAccesses, rangeAddresses, BitVec.add_assoc]
  rfl

def suffixEvents (ip sp input output : Val) : List Event :=
  (staticEvents ip scanInit [[], []] ++ foldEvents 6 (ip + 6#64) (input + 48#64)) ++
    staticEvents (ip + 48#64) emitCode (emitAccesses sp output)

theorem suffix_observations (s : Cpu) (live : s.ms = none) :
    observations selectSign s = suffixEvents s.rip (s.regs.get .rsp) (s.regs.get .rbp) (s.regs.get .rbx) := by
  rw [select_split, observations_append, scan_observations _ live]
  change _ ++ observations emitCode (scanned s) = _
  have scan := scan_effect s live
  rw [emit_observations _ scan.live, scan.pc, scan.kept .rsp (by decide) (by decide),
    scan.kept .rbx (by decide) (by decide)]
  rfl

end Crypto.BlsFp2SignBit.X86_64.StandardCall
