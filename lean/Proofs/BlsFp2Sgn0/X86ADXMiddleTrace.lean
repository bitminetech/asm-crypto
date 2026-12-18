import Proofs.BlsFp2Sgn0.X86Prepare
import Proofs.BlsFp2Sgn0.X86ADXWrapperTrace

namespace Crypto.BlsFp2Sgn0.X86_64.ADX

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256.X86_64 (staticEvents rangeEvents rangeAddresses localAccesses rangeEvents_append)
open Crypto.BlsFp2SignBit.X86_64.StandardCall (fold_effect lea_from)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect execute_append)

def beginEvents (pc sp : Val) := staticEvents pc startRead [[⟨false, sp, 8⟩], [], [], []]

def scanEvents (pc cursor : Val) : Nat → List Event
  | 0 => []
  | n + 1 => staticEvents pc foldWord [[⟨false, cursor, 8⟩], []] ++ scanEvents (pc + 7#64) (cursor + 8#64) n

def argsEvents (pc : Val) := staticEvents pc (testCode ++ arguments 48) [[], [], [], [], []]

def middleEvents (pc sp : Val) :=
  beginEvents pc sp ++ (scanEvents (pc + 14#64) sp 6 ++ argsEvents (pc + 56#64))

private theorem begin_observes (s : Cpu) (live : s.ms = none) :
    rangeEvents startRead s = beginEvents s.rip (s.regs.get .rsp) := by
  let loadOp := loadWord .r12 .rsp 0 4
  let maskOp : Instr := ⟨.bin .and .d (.reg .r12) (.imm 1), 4⟩
  let placeOp : Instr := ⟨.lea .q .rcx (fromReg .rsp), 4⟩
  let clearOp : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  let loaded := step loadOp s
  have read := load_word_effect s .r12 .rsp 0 4 live
  have loadIP : loaded.rip = s.rip + 4#64 := congrArg Cpu.rip read
  have running : loaded.ms = none := (congrArg Cpu.ms read).trans live
  let masked := step maskOp loaded
  have mask := step_and_reg_op (s := loaded) (len := 4) .d .r12 false (.imm 1)
    (show Live loaded from running) rfl
  have maskIP : masked.rip = loaded.rip + 4#64 := congrArg Cpu.rip mask
  have maskLive : masked.ms = none := (congrArg Cpu.ms mask).trans running
  let placed := step placeOp masked
  have place := lea_from masked .rcx .rsp 0 4 maskLive
  have placeIP : placed.rip = masked.rip + 4#64 := congrArg Cpu.rip place
  change [(s.rip, loadOp, (localAccesses s loadOp).getD []),
    (loaded.rip, maskOp, []), (masked.rip, placeOp, []), (placed.rip, clearOp, [])] = _
  have access : localAccesses s loadOp = some [⟨false, s.regs.get .rsp, 8⟩] := by
    simp [loadOp, loadWord, localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      fromReg, Ea.addr, Ea.offset, Size.bytes]
  rw [access, placeIP, maskIP, loadIP]
  simp [beginEvents, startRead, staticEvents, rangeAddresses, loadOp, maskOp, placeOp, clearOp, loadWord,
    BitVec.add_assoc]

theorem fold_observes (s : Cpu) (n : Nat) (live : s.ms = none) :
    rangeEvents (List.replicate n foldWord).flatten s = scanEvents s.rip (s.regs.get .rcx) n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, rangeEvents_append]
    have effect : execute foldWord s = _ := fold_effect s live
    change rangeEvents foldWord s ++ rangeEvents (List.replicate n foldWord).flatten (execute foldWord s) = _
    have nextLive : (execute foldWord s).ms = none := (congrArg Cpu.ms effect).trans live
    rw [ih _ nextLive, effect]
    have head : rangeEvents foldWord s = staticEvents s.rip foldWord [[⟨false, s.regs.get .rcx, 8⟩], []] := by
      have first (t : Cpu) :
          localAccesses t (⟨.bin .or .q (.reg .rax) (.mem (fromReg .rcx)), 3⟩ : Instr) =
            some [⟨false, t.regs.get .rcx, 8⟩] := by
        simp [localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset, Size.bytes]
      have ip : (step ⟨.bin .or .q (.reg .rax) (.mem (fromReg .rcx)), 3⟩ s).rip = s.rip + 3#64 := by
        rw [step_or_reg_op .q .rax false (.mem (fromReg .rcx)) (show Live s from live) rfl]
      simp only [foldWord, rangeEvents, first, Option.getD_some, ip, staticEvents, rangeAddresses,
        List.zip_cons_cons, List.zip_nil_left]
      rfl
    rw [head]
    simp [scanEvents, Regs.get_set_same, Regs.get_set_ne]

set_option maxRecDepth 14000 in
theorem args_observes (s : Cpu) (live : s.ms = none) : rangeEvents (testCode ++ arguments 48) s = argsEvents s.rip := by
  let tested := step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s
  have test := step_test_reg_reg (s := s) (len := 3) .q .rax .rax (show Live s from live)
  have testLive : tested.ms = none := (congrArg Cpu.ms test).trans live
  let marked := step setZero tested
  have mark := mark_zero tested testLive
  have markLive : marked.ms = none := (congrArg Cpu.ms mark).trans testLive
  have wider := widen_zero marked markLive
  change (_, _, _) :: (_, _, _) :: (_, _, _) :: rangeEvents (arguments 48) (step widenZero marked) = _
  rw [wider]
  dsimp only [marked]
  rw [mark]
  dsimp only [tested]
  rw [test]
  simp [testCode, argsEvents, staticEvents, rangeAddresses, rangeEvents, arguments, lea_from, live,
    setZero, widenZero, localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, BitVec.add_assoc]

theorem second_observations (s : Cpu) (live : s.ms = none) :
    observations beforeSecond s = middleEvents s.rip (s.regs.get .rsp) := by
  have start := scan_start s live
  have scannedFacts := scan_finish s live
  change rangeEvents beforeSecond s = _
  rw [beforeSecond_split, rangeEvents_append, begin_observes s live]
  change _ ++ rangeEvents (scanCode ++ (testCode ++ arguments 48)) (execute startRead s) = _
  rw [rangeEvents_append]
  change _ ++ (rangeEvents scanCode (execute startRead s) ++ rangeEvents (testCode ++ arguments 48) (scanned s)) = _
  rw [scanCode, fold_observes _ _ start.live, args_observes _ scannedFacts.live, start.pc, start.cursor, scannedFacts.pc]
  rfl

end Crypto.BlsFp2Sgn0.X86_64.ADX
