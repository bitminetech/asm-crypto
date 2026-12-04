import Proofs.X25519Invert.X86PublicControl

namespace Crypto.X25519.Invert.X86_64

open X86 Crypto.Baseline
open Crypto.X25519.Mul.X86_64 (publicEvents)

private theorem target_canonical {base : Val} {a : Authority} (rights : CodeRights base a) :
    canonical (base + BitVec.ofNat 64 multiplyOffset) = true := by
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using (rights.multiply.code 0 (by decide +kernel)).1

attribute [local irreducible] afterSquare CallSite.product

set_option maxHeartbeats 1200000 in
theorem round_public {base : Val} {a b : Authority} {s t : Cpu} (i : Fin 255)
    (pcS : s.rip = base + 0x5d#64) (pcT : t.rip = base + 0x5d#64)
    (liveS : s.ms = none) (liveT : t.ms = none) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (rights : CodeRights base a) (left : RoundExit base a s i) (right : RoundExit base b t i) :
    roundEvents s i = roundEvents t i := by
  have canonical := target_canonical rights
  have square := CallSite.square.events_public pcS pcT liveS liveT stack left.squareArgs right.squareArgs canonical
  have table : publicEvents tableCode (CallSite.square.product s) = publicEvents tableCode (CallSite.square.product t) := by
    rw [table_observations _ i left.squareSerial.live left.squareIndex,
      table_observations _ i right.squareSerial.live right.squareIndex, left.squarePC, right.squarePC]
    simp only [tableAddress, left.squarePC, right.squarePC]
  have latch : publicEvents latchCode (afterProducts s i) = publicEvents latchCode (afterProducts t i) := by
    rw [latch_observations _ left.latchLive, latch_observations _ right.latchLive, left.latchPC, right.latchPC]
  unfold roundEvents afterProductsEvents afterSquareEvents
  rw [square, table, latch]
  cases bit : exponent.testBit i.val with
  | false => simp only [Bool.false_eq_true, if_false]
  | true =>
    have startS : (afterSquare s).rip = base + 0x8d#64 := by simpa only [bit, if_true] using left.tablePC
    have startT : (afterSquare t).rip = base + 0x8d#64 := by simpa only [bit, if_true] using right.tablePC
    obtain ⟨argsS, _⟩ := left.optionalProduct bit
    obtain ⟨argsT, _⟩ := right.optionalProduct bit
    have preserved {auth : Authority} {u : Cpu} (round : RoundExit base auth u i) :
        (afterSquare u).regs.get .rsp = u.regs.get .rsp := by
      rw [round.tableStack, round.squareSerial.stack, round.squareArgs.stack, BitVec.sub_add_cancel]
    have same := (preserved left).trans (stack.trans (preserved right).symm)
    have product := CallSite.multiply.events_public startS startT left.tableLive right.tableLive same argsS argsT canonical
    simp only [if_true, product]

theorem loop_public {base : Val} {a b : Authority} (s t : Cpu) (n : Nat) (fits : n < 255)
    (pcS : s.rip = base + 0x5d#64) (pcT : t.rip = base + 0x5d#64)
    (indexS : s.regs.get .r12 = BitVec.ofNat 64 n) (indexT : t.regs.get .r12 = BitVec.ofNat 64 n)
    (liveS : s.ms = none) (liveT : t.ms = none) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (codeS : CodeState base s) (codeT : CodeState base t) (rightsS : CodeRights base a) (rightsT : CodeRights base b)
    (tableS : TableRights base a) (tableT : TableRights base b) (grantsS : StackGrants a s) (grantsT : StackGrants b t) :
    loopEvents n fits s = loopEvents n fits t := by
  induction n generalizing s t with
  | zero =>
    let i : Fin 255 := ⟨0, fits⟩
    exact round_public i pcS pcT liveS liveT stack rightsS
      (round_replay s i pcS indexS liveS codeS rightsS tableS grantsS)
      (round_replay t i pcT indexT liveT codeT rightsT tableT grantsT)
  | succ n ih =>
    let i : Fin 255 := ⟨n + 1, fits⟩
    have left := round_replay s i pcS indexS liveS codeS rightsS tableS grantsS
    have right := round_replay t i pcT indexT liveT codeT rightsT tableT grantsT
    have counter {auth : Authority} (u : Cpu) (round : RoundExit base auth u i) :
        (runRound u i).regs.get .r12 = BitVec.ofNat 64 n := by
      rw [round.index]
      change BitVec.ofNat 64 (n + 1) - 1#64 = _
      rw [BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    exact congrArg₂ List.append
      (round_public i pcS pcT liveS liveT stack rightsS left right)
      (ih _ _ (by omega) (by simpa [i] using left.pc) (by simpa [i] using right.pc)
        (counter _ left) (counter _ right) left.live right.live (left.stack.trans (stack.trans right.stack.symm))
        (left.path.keeps_images codeS rightsS tableS) (right.path.keeps_images codeT rightsT tableT)
        (grantsS.transport left.stack) (grantsT.transport right.stack))

end Crypto.X25519.Invert.X86_64
