import Proofs.X25519Invert.X86PublicControl
import Proofs.AES128CTR.X86FrameTrace

namespace Crypto.X25519.Invert.X86_64

open X86 Crypto.Baseline
open Crypto.X25519.Mul.Standard.X86_64 (publicEvents)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (scalarShape scalar_accesses)
open Crypto.AES128CTR.X86_64 (PublicRegisters observations ctr_scalar_accesses)

private theorem target_canonical {base : Val} {a : Authority} (rights : CodeRights base a) :
    canonical (base + BitVec.ofNat 64 multiplyOffset) = true := by
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using (rights.multiply.code 0 (by decide +kernel)).1

theorem scalar_trace (ops : List Instr) (s : Cpu)
    (forms : ops.all (fun i => (scalarShape i.op).isSome) = true) : publicEvents ops s = observations ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih =>
    obtain ⟨shape, _⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp forms i List.mem_cons_self)
    have scalar : Crypto.X86_64.ScalarLeaf i := ⟨shape.val, shape.property⟩
    rw [publicEvents, observations, scalar_accesses scalar, ctr_scalar_accesses scalar,
      ih _ (List.all_eq_true.mpr fun j hj => List.all_eq_true.mp forms j (List.mem_cons_of_mem _ hj))]

attribute [local irreducible] afterSquare CallSite.product

set_option maxHeartbeats 1200000 in
theorem round_public {base : Val} {a b : Authority} {s t : Cpu} (i : Fin 255)
    (pcS : s.rip = base + 0x3e#64) (pcT : t.rip = base + 0x3e#64)
    (liveS : s.ms = none) (liveT : t.ms = none) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (source : s.regs.get .r13 = t.regs.get .r13)
    (grantsS : StackGrants a s) (grantsT : StackGrants b t)
    (rights : CodeRights base a) (left : RoundExit base a s i) (right : RoundExit base b t i) :
    roundEvents s i = roundEvents t i := by
  have canonical := target_canonical rights
  have square := CallSite.square.events_public pcS pcT liveS liveT stack source grantsS.inputApart grantsT.inputApart left.squareArgs right.squareArgs canonical
  have table : publicEvents tableCode (CallSite.square.product s) = publicEvents tableCode (CallSite.square.product t) := by
    rw [table_observations _ i left.squareSerial.live left.squareIndex,
      table_observations _ i right.squareSerial.live right.squareIndex, left.squarePC, right.squarePC]
    simp only [tableAddress, left.squarePC, right.squarePC]
  have latch : publicEvents latchCode (afterProducts s i) = publicEvents latchCode (afterProducts t i) := by
    rw [latch_observations _ left.latchLive, latch_observations _ right.latchLive, left.latchPC, right.latchPC]
  unfold roundEvents afterProductsEvents afterSquareEvents
  rw [square, table, latch]
  cases bit : exponent.testBit i.val with
  | false =>
    have start : (afterSquare s).rip = (afterSquare t).rip := left.tablePC.trans right.tablePC.symm
    have localSP := (left.tableStack.trans (product_stack left.squareArgs left.squareSerial)).trans
      (stack.trans ((right.tableStack.trans (product_stack right.squareArgs right.squareSerial))).symm)
    have regs : PublicRegisters [.rsp] (afterSquare s) (afterSquare t) := ⟨start, by
      intro reg hit
      obtain rfl := List.mem_singleton.mp hit
      exact localSP⟩
    have forms : retainSquare.all (fun i => (scalarShape i.op).isSome) = true := by decide +kernel
    have static := (Crypto.AES128CTR.X86_64.public_fragment (ops := retainSquare) regs
      (by decide +kernel) (retain_effect _ left.tableLive).live (retain_effect _ right.tableLive).live).1
    simp only [Bool.false_eq_true, if_false, scalar_trace _ _ forms, static]
  | true =>
    have startS : (afterSquare s).rip = base + 0x6c#64 := by simpa only [bit, if_true] using left.tablePC
    have startT : (afterSquare t).rip = base + 0x6c#64 := by simpa only [bit, if_true] using right.tablePC
    obtain ⟨argsS, serialS, _⟩ := left.optionalProduct bit
    obtain ⟨argsT, serialT, _⟩ := right.optionalProduct bit
    have preserved {auth : Authority} {u : Cpu} (round : RoundExit base auth u i) :
        (afterSquare u).regs.get .rsp = u.regs.get .rsp :=
      round.tableStack.trans (product_stack round.squareArgs round.squareSerial)
    have same := (preserved left).trans (stack.trans (preserved right).symm)
    have src := left.tableSource.trans (source.trans right.tableSource.symm)
    have gS := grantsS.transport (preserved left) left.tableSource
    have gT := grantsT.transport (preserved right) right.tableSource
    have product := CallSite.multiply.events_public startS startT left.tableLive right.tableLive same src
      gS.inputApart gT.inputApart argsS argsT canonical
    have prep := (CallSite.multiply.prepare_pc left.tableLive startS).trans
      (CallSite.multiply.prepare_pc right.tableLive startT).symm
    have skipPC := (CallSite.multiply.product_position left.tableLive argsS serialS).trans
      ((congrArg (· + 5#64) prep).trans (CallSite.multiply.product_position right.tableLive argsT serialT).symm)
    have skip : publicEvents [skipCopy] (CallSite.multiply.product (afterSquare s)) =
        publicEvents [skipCopy] (CallSite.multiply.product (afterSquare t)) := by
      change [((CallSite.multiply.product (afterSquare s)).rip, skipCopy, [])] =
        [((CallSite.multiply.product (afterSquare t)).rip, skipCopy, [])]
      rw [skipPC]
    simp only [if_true, product, skip]

theorem loop_public {base : Val} {a b : Authority} (s t : Cpu) (n : Nat) (fits : n < 255)
    (pcS : s.rip = base + 0x3e#64) (pcT : t.rip = base + 0x3e#64)
    (indexS : s.regs.get .r12 = BitVec.ofNat 64 n) (indexT : t.regs.get .r12 = BitVec.ofNat 64 n)
    (liveS : s.ms = none) (liveT : t.ms = none) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (source : s.regs.get .r13 = t.regs.get .r13)
    (codeS : CodeState base s) (codeT : CodeState base t) (rightsS : CodeRights base a) (rightsT : CodeRights base b)
    (tableS : TableRights base a) (tableT : TableRights base b) (grantsS : StackGrants a s) (grantsT : StackGrants b t) :
    loopEvents n fits s = loopEvents n fits t := by
  induction n generalizing s t with
  | zero =>
    let i : Fin 255 := ⟨0, fits⟩
    exact round_public i pcS pcT liveS liveT stack source grantsS grantsT rightsS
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
      (round_public i pcS pcT liveS liveT stack source grantsS grantsT rightsS left right)
      (ih _ _ (by omega) (by simpa [i] using left.pc) (by simpa [i] using right.pc)
        (counter _ left) (counter _ right) left.live right.live (left.stack.trans (stack.trans right.stack.symm))
        (left.source.trans (source.trans right.source.symm))
        (left.path.keeps_images codeS rightsS tableS) (right.path.keeps_images codeT rightsT tableT)
        (grantsS.transport left.stack left.source) (grantsT.transport right.stack right.source))

end Crypto.X25519.Invert.X86_64
