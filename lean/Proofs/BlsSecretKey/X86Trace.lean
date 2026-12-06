import Proofs.BlsSecretKey.X86Replay
import Proofs.KzgFrFromDigest.X86Trace
import Proofs.Poly1305.X86AeadEffects

namespace Crypto.BlsSecretKey.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg relative returnInstr)
open Crypto.X86_64 (Event)
open Crypto.Kzg.FrFromDigest.X86_64 (observe observe_append fromAddresses slot)
open Crypto.Poly1305.X86_64 (execute_append loadWord move move_effect immediate immediate_effect saveWord save_word_effect)
open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.P256.ModAdd.X86_64 (step_sbb_operand)

def entryEvents (pc key : Val) : List Event :=
  fromAddresses loadKey pc [slot false (key + 24#64), [], slot false (key + 16#64), [],
    slot false (key + 8#64), [], slot false key, []]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 4500000 in
theorem observe_load (s : Cpu) (live : s.ms = none) :
    observe loadKey s = some (entryEvents s.rip (s.regs.get .rdi)) := by
  have observeLimb (s : Cpu) (r : GPR) (off : Val) (n : Nat) (live : s.ms = none) :
      observe (loadLimb r off n) s =
        some (fromAddresses (loadLimb r off n) s.rip [slot false (s.regs.get .rdi + off), []]) := by
    have loadPC : (step (loadWord r .rdi off n) s).rip = s.rip + BitVec.ofNat 64 n := by
      rw [loadWord, step_mov_reg_mem _ _ _ live rfl]
    simp only [loadLimb, observe, fromAddresses, loadPC]
    simp [localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      loadWord, fromReg, Ea.addr, Ea.offset]
  let a := loadedLimb s .rax 24 4
  let b := loadedLimb a .rcx 16 4
  let c := loadedLimb b .rdx 8 4
  have regroup : loadKey = loadLimb .rax 24 4 ++ (loadLimb .rcx 16 4 ++
      (loadLimb .rdx 8 4 ++ loadLimb .r8 0 3)) := rfl
  have hA : a.ms = none := live
  have hB : b.ms = none := live
  have hC : c.ms = none := live
  rw [regroup, observe_append, observeLimb s _ _ _ live, load_limb _ _ _ _ live]
  rw [observe_append (loadLimb .rcx 16 4), observeLimb a _ _ _ hA, load_limb a _ _ _ hA]
  rw [observe_append (loadLimb .rdx 8 4), observeLimb b _ _ _ hB, load_limb b _ _ _ hB]
  rw [observeLimb c _ _ _ hC]
  simp (config := {decide := true}) [entryEvents, loadKey, loadLimb, fromAddresses, a, b, c, loadedLimb,
    Regs.get_set_ne, BitVec.add_assoc]

theorem observe_combine (s : Cpu) (live : s.ms = none) :
    observe combine s = some (fromAddresses combine s.rip [[], [], [], []]) := by
  let op (r : GPR) : Instr := ⟨.bin .or .q (.reg .r9) (.reg r), 3⟩
  let a := step (move .r9 .rax) s
  let b := step (op .rcx) a
  let c := step (op .rdx) b
  have moved : a = _ := move_effect s .r9 .rax live
  have aliveA : a.ms = none := (congrArg Cpu.ms moved).trans live
  have oredA : b = _ := or_word_effect a .r9 .rcx 3 aliveA
  have aliveB : b.ms = none := (congrArg Cpu.ms oredA).trans aliveA
  have oredB : c = _ := or_word_effect b .r9 .rdx 3 aliveB
  have pcA : a.rip = s.rip + 3#64 := congrArg Cpu.rip moved
  have pcB : b.rip = a.rip + 3#64 := congrArg Cpu.rip oredA
  have pcC : c.rip = b.rip + 3#64 := congrArg Cpu.rip oredB
  change some [(s.rip, move .r9 .rax, []), (a.rip, op .rcx, []), (b.rip, op .rdx, []),
    (c.rip, op .r8, [])] = _
  rw [pcC, pcB, pcA]
  rfl

def comparisonEvents (base : Val) : List Event :=
  fromAddresses compare (base + 0x27#64)
    [slot false (poolAddress base), [], slot false (poolAddress base + 8#64),
      [], slot false (poolAddress base + 16#64), [], slot false (poolAddress base + 24#64)]

private theorem compare_observes (carry : Bool) (dst : GPR) (limb site : Nat) (s : Cpu) (base : Val)
    (start : s.rip = base + BitVec.ofNat 64 site)
    (offset : BitVec.ofNat 64 site + 7#64 + BitVec.ofInt 64 (modulusOffset + limb - (site + 7)) =
      BitVec.ofInt 64 modulusOffset + BitVec.ofNat 64 limb) :
    observe [compareLimb (if carry then .sbb else .cmp) dst limb site] s =
      some [(s.rip, compareLimb (if carry then .sbb else .cmp) dst limb site, slot false (poolAddress base + BitVec.ofNat 64 limb))] := by
  have address : s.rip + BitVec.ofNat 64 7 +
      BitVec.ofInt 64 (modulusOffset + limb - (site + 7)) = poolAddress base + BitVec.ofNat 64 limb := by
    have relocated := congrArg (base + ·) offset
    simpa only [start, poolAddress, BitVec.add_assoc] using relocated
  cases carry <;> simp (config := {decide := true}) [compareLimb, observe, relative, localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, address]

private theorem observe_move_compare (s : Cpu) (base : Val) (r : GPR) (limb site : Nat)
    (live : s.ms = none) (position : s.rip + 3#64 = base + BitVec.ofNat 64 site)
    (offset : BitVec.ofNat 64 site + 7#64 + BitVec.ofInt 64 (modulusOffset + limb - (site + 7)) =
      BitVec.ofInt 64 modulusOffset + BitVec.ofNat 64 limb) :
    observe (moveCompare r limb site) s = some [(s.rip, move .r10 r, []),
      (base + BitVec.ofNat 64 site, compareLimb .sbb .r10 limb site,
        slot false (poolAddress base + BitVec.ofNat 64 limb))] := by
  change observe (move .r10 r :: [compareLimb .sbb .r10 limb site]) s = _
  have test := compare_observes true .r10 limb site (step (move .r10 r) s) base
    (by rw [move_effect _ _ _ live]; exact position) offset
  simp only [if_true] at test
  rw [observe, test]
  have cursor : (step (move .r10 r) s).rip = base + BitVec.ofNat 64 site := by
    rw [move_effect _ _ _ live]
    exact position
  rw [cursor]
  simp [move_effect _ _ _ live, move, localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, position]
  all_goals rfl

set_option maxRecDepth 13000 in
set_option maxHeartbeats 4000000 in
theorem observe_comparison (s : Cpu) (base : Val) (start : s.rip = base + 0x27#64) (live : s.ms = none) :
    observe compare s = some (comparisonEvents base) := by
  let a := step (compareLimb .cmp .rax 0 0x27) s
  let b := execute (moveCompare .rcx 8 0x31) a
  let c := execute (moveCompare .rdx 16 0x3b) b
  have first : Comparison s a _ := first_compare s base start live
  have aPC : a.rip = base + 0x2e#64 := by rw [first.pc, start, BitVec.add_assoc]; rfl
  have atA : a.rip + 3#64 = base + BitVec.ofNat 64 0x31 := by rw [aPC, BitVec.add_assoc]; rfl
  have aLive : a.ms = none := first.live.trans live
  have second := move_compare a base .rcx 8 0x31 aLive atA (by decide +kernel)
  have bLive : b.ms = none := second.2.2.1
  have bPC : b.rip = base + 0x38#64 := by
    rw [show b.rip = a.rip + 10#64 from second.2.2.2.1, aPC, BitVec.add_assoc]
    rfl
  have atB : b.rip + 3#64 = base + BitVec.ofNat 64 0x3b := by rw [bPC, BitVec.add_assoc]; rfl
  have third := move_compare b base .rdx 16 0x3b bLive atB (by decide +kernel)
  have cLive : c.ms = none := third.2.2.1
  have cPC : c.rip = base + 0x42#64 := by
    rw [show c.rip = b.rip + 10#64 from third.2.2.2.1, bPC, BitVec.add_assoc]
    rfl
  have atC : c.rip + 3#64 = base + BitVec.ofNat 64 0x45 := by rw [cPC, BitVec.add_assoc]; rfl
  have grouped : compare = [compareLimb .cmp .rax 0 0x27] ++
      (moveCompare .rcx 8 0x31 ++ (moveCompare .rdx 16 0x3b ++ moveCompare .r8 24 0x45)) := rfl
  have headTrace := compare_observes false .rax 0 0x27 s base start (by decide +kernel)
  simp only [Bool.false_eq_true, if_false] at headTrace
  rw [grouped, observe_append, headTrace]
  have execHead : execute [compareLimb .cmp .rax 0 0x27] s = a := rfl
  rw [execHead, observe_append (moveCompare .rcx 8 0x31), observe_move_compare a base .rcx 8 0x31 aLive atA (by decide +kernel)]
  change _ = _
  rw [show execute (moveCompare .rcx 8 0x31) a = b from rfl, observe_append (moveCompare .rdx 16 0x3b),
    observe_move_compare b base .rdx 16 0x3b bLive atB (by decide +kernel)]
  rw [show execute (moveCompare .rdx 16 0x3b) b = c from rfl,
    observe_move_compare c base .r8 24 0x45 cLive atC (by decide +kernel)]
  simp only [comparisonEvents, compare, fromAddresses, move, start, aPC, bPC, cPC, BitVec.add_assoc, BitVec.add_zero]
  rfl

theorem observe_test (s : Cpu) (live : s.ms = none) :
    observe test s = some (fromAddresses test s.rip [[], [], []]) := by
  change observe [maskInstr, zeroInstr, branchInstr] s = _
  rw [observe, mask_effect _ live, observe, test_effect _ (show (masked s).ms = none from live)]
  rfl

def returnEvents (accepted : Bool) (pc out rsp : Val) : List Event :=
  if accepted then
    fromAddresses success pc [slot true out, slot true (out + 8#64), slot true (out + 16#64),
      slot true (out + 24#64), [], slot false rsp]
  else fromAddresses X86_64.failure pc [[], slot false rsp]

theorem observe_return (s : Cpu) (live : s.ms = none) (accepted : Bool) :
    observe (if accepted then success else X86_64.failure) s =
      some (returnEvents accepted s.rip (s.regs.get .rsi) (s.regs.get .rsp)) := by
  cases accepted
  · simp only [Bool.false_eq_true, if_false, X86_64.failure, observe, immediate_effect _ _ 4 (by decide +kernel) live,
      returnEvents, fromAddresses]
    rfl
  · let a := step (saveWord .rsi 0 .rax 3) s
    let b := step (saveWord .rsi 8 .rcx 4) a
    let c := step (saveWord .rsi 16 .rdx 4) b
    let d := step (saveWord .rsi 24 .r8 4) c
    let e := step (immediate .rax 0) d
    have saveA : a = _ := save_word_effect s .rsi 0 .rax 3 live
    have aliveA : a.ms = none := (congrArg Cpu.ms saveA).trans live
    have saveB : b = _ := save_word_effect a .rsi 8 .rcx 4 aliveA
    have aliveB : b.ms = none := (congrArg Cpu.ms saveB).trans aliveA
    have saveC : c = _ := save_word_effect b .rsi 16 .rdx 4 aliveB
    have aliveC : c.ms = none := (congrArg Cpu.ms saveC).trans aliveB
    have saveD : d = _ := save_word_effect c .rsi 24 .r8 4 aliveC
    have aliveD : d.ms = none := (congrArg Cpu.ms saveD).trans aliveC
    have mark : e = _ := immediate_effect d .rax 0 (by decide +kernel) aliveD
    have pcA : a.rip = s.rip + 3#64 := congrArg Cpu.rip saveA
    have pcB : b.rip = a.rip + 4#64 := congrArg Cpu.rip saveB
    have pcC : c.rip = b.rip + 4#64 := congrArg Cpu.rip saveC
    have pcD : d.rip = c.rip + 4#64 := congrArg Cpu.rip saveD
    have pcE : e.rip = d.rip + 5#64 := congrArg Cpu.rip mark
    have regsA : a.regs = s.regs := by rw [saveA]
    have regsB : b.regs = s.regs := by rw [saveB]; exact regsA
    have regsC : c.regs = s.regs := by rw [saveC]; exact regsB
    have regsD : d.regs = s.regs := by rw [saveD]; exact regsC
    have linkE : e.regs.get .rsp = s.regs.get .rsp := by rw [mark, Regs.get_set_ne _ _ _ _ (by decide), regsD]
    have one (u : Cpu) (off : Val) (v : GPR) (n : Nat) :
        localAccesses u (saveWord .rsi off v n) = some (slot true (u.regs.get .rsi + off)) := by
      simp [saveWord, fromReg, Ea.addr, Ea.offset, localAccesses, Crypto.Poly1305.X86_64.localAccesses,
        Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
    simp only [if_true, success, observe, returnEvents, fromAddresses]
    rw [one s, one a, one b, one c]
    change some [(s.rip, saveWord .rsi 0 .rax 3, slot true (s.regs.get .rsi + 0)),
      (a.rip, saveWord .rsi 8 .rcx 4, slot true (a.regs.get .rsi + 8)),
      (b.rip, saveWord .rsi 16 .rdx 4, slot true (b.regs.get .rsi + 16)),
      (c.rip, saveWord .rsi 24 .r8 4, slot true (c.regs.get .rsi + 24)),
      (d.rip, immediate .rax 0, []), (e.rip, returnInstr, slot false (e.regs.get .rsp))] = _
    simp only [pcE, pcD, pcC, pcB, pcA, regsC, regsB, regsA, linkE, show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
    rfl

end Crypto.BlsSecretKey.X86_64
