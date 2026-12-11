import Proofs.X25519Invert.RISCV64PublicControl

namespace Crypto.X25519.Invert.RISCV64

set_option maxRecDepth 16384

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow publicPath)

theorem after_square_source (s : CPU) (i : Fin 255) {base : Addr} (round : RoundExit base s i) :
    (afterSquare s).reg 19#5 = s.reg 19#5 := by
  have regs := (table_effect (CallSite.square.product s) i round.squareIndex round.tableValue).2.2
  exact (regs 19#5 (by decide) (by decide)).trans
    (CallSite.square.product_keeps s _ (by decide) (by decide) (by decide) (by decide) (by decide))

theorem round_source (s : CPU) (i : Fin 255) {base : Addr} (round : RoundExit base s i) :
    (runRound s i).reg 19#5 = s.reg 19#5 := by
  refine (latch_keeps (afterProducts s i) _ (by decide)).trans ?_
  have kept := after_square_source s i round
  cases bit : exponent.testBit i.val
  · simp only [afterProducts, bit, Bool.false_eq_true, if_false]
    exact ((retain_effect (afterSquare s)).regs 19#5 (by decide)).trans kept
  · simp only [afterProducts, bit, if_true]
    have product := CallSite.multiply.product_keeps (afterSquare s) 19#5
      (by decide) (by decide) (by decide) (by decide) (by decide)
    exact product.trans kept

attribute [local irreducible] CallSite.product afterSquare

set_option maxHeartbeats 1200000 in
theorem round_public {base : Addr} {s t : CPU} (i : Fin 255)
    (pcS : s.pc = base + 0x2e#64) (pcT : t.pc = base + 0x2e#64) (stack : s.reg 2#5 = t.reg 2#5)
    (source : s.reg 19#5 = t.reg 19#5)
    (codeS : LinkedCodeLoaded base s.mem) (codeT : LinkedCodeLoaded base t.mem)
    (rightsS : CodeRights base s) (rightsT : CodeRights base t)
    (grantsS : StackGrants s) (grantsT : StackGrants t)
    (left : RoundExit base s i) (right : RoundExit base t i) :
    roundEvents s i = roundEvents t i := by
  have square := CallSite.square.events_public pcS pcT stack source codeS codeT rightsS rightsT grantsS grantsT
  have table : observations tableCode (CallSite.square.product s) = observations tableCode (CallSite.square.product t) := by
    rw [table_observations _ i left.squareIndex, table_observations _ i right.squareIndex]
    have pc := left.squarePC.trans right.squarePC.symm
    simp only [tableAddress, pc]
  have latch : observations latchCode (afterProducts s i) = observations latchCode (afterProducts t i) := by
    rw [latch_observations, latch_observations, left.latchPC, right.latchPC]
  unfold roundEvents afterProductsEvents afterSquareEvents
  rw [square.1, table, latch]
  cases bit : exponent.testBit i.val with
  | false =>
    have atCopy := left.tablePC.trans right.tablePC.symm
    have copySP := left.tableStack.trans (stack.trans right.tableStack.symm)
    have flow : PublicFlow [2#5] (afterSquare s) (afterSquare t) := ⟨atCopy, by
      intro reg member
      obtain rfl := List.mem_singleton.mp member
      exact copySP⟩
    have static : (projectAll retainSquare).bind (fun program => publicPath program [2#5]) = some [2#5] := by
      decide +kernel
    simp only [Bool.false_eq_true, if_false, (public_fragment flow static).1]
  | true =>
    have startS : (afterSquare s).pc = base + 0x58#64 := by simpa only [bit, if_true] using left.tablePC
    have startT : (afterSquare t).pc = base + 0x58#64 := by simpa only [bit, if_true] using right.tablePC
    have localStack := left.tableStack.trans (stack.trans right.tableStack.symm)
    have src := (after_square_source s i left).trans (source.trans (after_square_source t i right).symm)
    have product := CallSite.multiply.events_public startS startT localStack src
      (left.tablePath.keeps_code codeS) (right.tablePath.keeps_code codeT)
      (left.tablePath.keeps_code_rights rightsS) (right.tablePath.keeps_code_rights rightsT)
      left.tableGrants right.tableGrants
    have skip : observations [skipCopy] (CallSite.multiply.product (afterSquare s)) =
        observations [skipCopy] (CallSite.multiply.product (afterSquare t)) := by
      change [[Access.fetch (CallSite.multiply.product (afterSquare s)).pc 2]] =
        [[Access.fetch (CallSite.multiply.product (afterSquare t)).pc 2]]
      rw [product.2]
    simp only [if_true, product.1, skip]

theorem loop_public {base : Addr} (s t : CPU) (n : Nat) (fits : n < 255)
    (pcS : s.pc = base + 0x2e#64) (pcT : t.pc = base + 0x2e#64)
    (indexS : s.reg 18#5 = BitVec.ofNat 64 n) (indexT : t.reg 18#5 = BitVec.ofNat 64 n)
    (stack : s.reg 2#5 = t.reg 2#5)
    (source : s.reg 19#5 = t.reg 19#5)
    (codeS : LinkedCodeLoaded base s.mem) (codeT : LinkedCodeLoaded base t.mem)
    (rightsS : CodeRights base s) (rightsT : CodeRights base t)
    (tableS : TableLoaded base s.mem) (tableT : TableLoaded base t.mem)
    (aligned : base.toNat % 8 = 0) (grantsS : StackGrants s) (grantsT : StackGrants t) :
    loopEvents n fits s = loopEvents n fits t := by
  induction n generalizing s t with
  | zero =>
    let i : Fin 255 := ⟨0, fits⟩
    exact round_public i pcS pcT stack source codeS codeT rightsS rightsT grantsS grantsT
      (round_replay s i pcS indexS codeS rightsS tableS aligned grantsS)
      (round_replay t i pcT indexT codeT rightsT tableT aligned grantsT)
  | succ n ih =>
    let i : Fin 255 := ⟨n + 1, fits⟩
    have left := round_replay s i pcS indexS codeS rightsS tableS aligned grantsS
    have right := round_replay t i pcT indexT codeT rightsT tableT aligned grantsT
    have counter (u : CPU) (round : RoundExit base u i) : (runRound u i).reg 18#5 = BitVec.ofNat 64 n := by
      rw [round.index]
      change BitVec.ofNat 64 (n + 1) - 1#64 = _
      rw [BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    exact congrArg₂ List.append
      (round_public i pcS pcT stack source codeS codeT rightsS rightsT grantsS grantsT left right)
      (ih _ _ (by omega) (by simpa [i] using left.pc) (by simpa [i] using right.pc)
        (counter _ left) (counter _ right) (left.frame.stack.trans (stack.trans right.frame.stack.symm))
        ((round_source s i left).trans (source.trans (round_source t i right).symm))
        (left.path.keeps_code codeS) (right.path.keeps_code codeT)
        (left.path.keeps_code_rights rightsS) (right.path.keeps_code_rights rightsT)
        (left.path.keeps_table tableS) (right.path.keeps_table tableT) left.grants right.grants)

end Crypto.X25519.Invert.RISCV64
