import Proofs.BlsSecretKey.RISCVPath

namespace Crypto.BlsSecretKey.RISCV64

open Crypto.RISCV64 (Addr CPU Access Reg)
open Crypto.Poly1305.RISCV64 (execute SameLeafAddresses LeafImage leaf_fragment_public)

structure SamePublic (s t : CPU) : Prop where
  pc : s.pc = t.pc
  stack : s.reg 2#5 = t.reg 2#5
  link : s.reg 1#5 = t.reg 1#5
  input : s.reg 10#5 = t.reg 10#5
  output : s.reg 11#5 = t.reg 11#5
  acceptance : validKey s ↔ validKey t

attribute [local irreducible] execute

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4200000 in
theorem public_trace {base : Addr} {s t : CPU} (same : SamePublic s t) (accepted : Bool)
    (modS : validModulus s) (modT : validModulus t)
    (validS : accepted = true ↔ validKey s) (validT : accepted = true ↔ validKey t)
    {headS compareS tailS headT compareT tailT : List (List Access)}
    (one : Path base s accepted headS compareS tailS) (two : Path base t accepted headT compareT tailT) :
    headS ++ compareS ++ tailS = headT ++ compareT ++ tailT := by
  have starting : SameLeafAddresses entryImage s t :=
    ⟨same.pc, same.link, same.stack, same.output, same.input⟩
  have first := leaf_fragment_public entryImage one.entry two.entry starting entry_checked
  let beganS := execute entryCode s
  let beganT := execute entryCode t
  have keepsEntry (r : Reg) (safe : entryCode.all (fun op => !(op.target == some r)) = true)
      (equal : s.reg r = t.reg r) : beganS.reg r = beganT.reg r :=
    (keeps s r safe).trans (equal.trans (keeps t r safe).symm)
  have frontS := entry_effect s
  have frontT := entry_effect t
  have comparing : SameLeafAddresses compareImage beganS beganT := by
    refine ⟨?_, keepsEntry 1 (by decide +kernel) same.link, keepsEntry 2 (by decide +kernel) same.stack,
      keepsEntry 11 (by decide +kernel) same.output, ?_⟩
    · exact frontS.1.trans ((congrArg (· + 322#64) same.pc).trans frontT.1.symm)
    · exact frontS.2.1.trans ((congrArg (· + BitVec.ofInt 64 modulusOffset) same.pc).trans frontT.2.1.symm)
  have middle := leaf_fragment_public compareImage one.comparison two.comparison comparing compare_checked
  let decidedS := execute prefixCode s
  let decidedT := execute prefixCode t
  have a : Decision s decidedS := decision s modS
  have b : Decision t decidedT := decision t modT
  have redirectA := (serial s modS accepted validS).branchTarget
  have redirectB := (serial t modT accepted validT).branchTarget
  have delivering : SameLeafAddresses outputImage decidedS decidedT := by
    refine ⟨redirectA.trans ((congrArg (· + if accepted then 410#64 else 422#64) same.pc).trans redirectB.symm),
      a.link.trans (same.link.trans b.link.symm), a.stack.trans (same.stack.trans b.stack.symm),
      a.result.trans (same.output.trans b.result.symm), ?_⟩
    exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  have last : tailS = tailT := by
    cases accepted
    · exact leaf_fragment_public outputImage one.delivery two.delivery delivering failure_checked
    · exact leaf_fragment_public outputImage one.delivery two.delivery delivering success_checked
  rw [first, middle, last]

end Crypto.BlsSecretKey.RISCV64
