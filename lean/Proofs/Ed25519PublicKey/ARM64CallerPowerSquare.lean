import Proofs.Ed25519PublicKey.ARM64LinkedPowerPath
import Proofs.Ed25519PublicKey.ARM64PowerLoopCore
import Proofs.Ed25519PublicKey.ARM64CallerFieldAccess
import Proofs.Ed25519PublicKey.ARM64PowerRoundBindings
import Proofs.Ed25519PublicKey.ARM64PowerLatchTrace

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Baseline (BorrowScope)
open Crypto.AES128CTR.ARM64 (nativeSaved decoded_register_frame)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.RISCV64 (wordOffset)

theorem PowerLoopText.transport {base s t} (text : PowerLoopText base s) (path : LinkedPath s t) :
    PowerLoopText base t := by
  obtain ⟨_, ran⟩ := path
  exact ⟨ran.keepsCode text.code, ran.keepsCode text.multiplication⟩

theorem powerLocalAddress (root : Word) (off : Nat) :
    root - 640#64 + BitVec.ofNat 64 off = pointStackAddress root (864 + off) := by
  unfold pointStackAddress
  rw [show 1504#64 = 640#64 + 864#64 from rfl, ← BitVec.sub_sub, BitVec.ofNat_add,
    ← BitVec.add_assoc, show BitVec.ofNat 64 864 = 864#64 from rfl, BitVec.sub_add_cancel]

theorem powerFieldAccess {root : Word} {s : Arm64.State} (stack : s.sp = root - 640#64)
    (out left right : Nat) (outFits : out + 896 ≤ 1504) (leftFits : left + 896 ≤ 1504) (rightFits : right + 896 ≤ 1504)
    (dst : s.readReg64 .x0 = s.sp + BitVec.ofNat 64 out)
    (src : s.readReg64 .x1 = s.sp + BitVec.ofNat 64 left)
    (rhs : s.readReg64 .x2 = s.sp + BitVec.ofNat 64 right)
    (fits : 1504 ≤ root.toNat) (align : root &&& 15#64 = 0#64) (perm : PointStackGrants root s) :
    FieldAccess .mul s := by
  have addr (off : Nat) : s.sp + BitVec.ofNat 64 off = pointStackAddress root (864 + off) := by
    rw [stack, powerLocalAddress]
  have readRight : ∀ i : Fin 4, s.mem.canRead (s.readReg64 .x2 + BitVec.ofNat 64 (i.val * 8)) 8 = true := by
    rw [rhs, addr right]
    exact pointField_readFromStack perm (864 + right) (by omega)
  apply pointFieldAccess_fromStack perm (864 + out) (864 + left) (by omega) (by omega)
    (dst.trans (addr out)) (src.trans (addr left)) readRight
  intro _
  refine ⟨800, by decide, stack.trans ?_, ?_⟩
  · simpa using powerLocalAddress root 0
  · unfold Arm64.State.spAligned
    rw [stack]
    exact beq_iff_eq.mpr (subAligned root 640 (by omega) (by decide) align)

private theorem squareSetupControl (s : Arm64.State) :
    (squareSite s).pc = s.pc + 12#64 ∧ (squareSite s).status = s.status := by
  refine ⟨?_, rfl⟩
  change s.pc + 4#64 + 4#64 + 4#64 = s.pc + 12#64
  rw [BitVec.add_assoc s.pc, BitVec.add_assoc s.pc]
  rfl

private theorem squareSavedRegister (s : Arm64.State) (r : Fin 3) :
    (squareEntry s).readReg64 (.gpr (BitVec.ofNat 5 (19 + r.val))) =
      s.readReg64 (.gpr (BitVec.ofNat 5 (19 + r.val))) := by
  have split : ∀ r : Fin 3, r = 0 ∨ r = 1 ∨ r = 2 := by decide +kernel
  rcases split r with rfl | rfl | rfl <;> rfl

structure PowerCallerSquare (root base table : Word) (s : Arm64.State) (i : Fin 255) : Prop where
  site : (squareSite s).pc = base + 84#64
  siteLive : (squareSite s).status = .Running
  access : FieldAccess .mul (squareEntry s)
  calleeText : (fieldProgram .mul (base + 320#64)).CodeLoaded (squareEntry s).mem
  squaredPC : (squared s).pc = base + 88#64
  squaredLive : (squared s).status = .Running
  squaredStack : (squared s).sp = root - 640#64
  squaredIndex : (squared s).readReg64 .x20 = BitVec.ofNat 64 i.val
  squaredTable : (squared s).readReg64 .x21 = table
  path : LinkedPath s (squared s)

set_option maxRecDepth 8192 in
theorem callerPower_squares {root base table s} (call : PowerLoopCaller root base table s)
    (i : Fin 255) (index : s.readReg64 .x20 = BitVec.ofNat 64 i.val) :
    PowerCallerSquare root base table s i := by
  have before := squareSetupControl s
  have site : (squareSite s).pc = base + 84#64 := by
    rw [before.1, call.pc, BitVec.add_assoc]
    rfl
  have live := before.2.trans call.live
  have prep := PowerPath.fragment power_decodes.2.2.1 call.pc call.text.code live
  have branch := linkedBranch_replays Ed25519PublicKeyImage.ARM64.fe_pow base (squareSite s) 84 (320#64 - 84#64)
    (by decide) power_decodes.2.2.2.1 site (prep.keepCode call.text.code) live
  have forms : [Arm64.Instr.bl (320#64 - 84#64)].all linkedInstruction = true := by decide +kernel
  have toward : LinkedPath s (squareEntry s) := prep.linked.trans (LinkedPath.from branch forms)
  have view := linkedBranch_effect (squareSite s) (320#64 - 84#64)
  have args := squareArguments s
  have moved := args.2.2.2.1.symm
  have stack := args.2.2.2.1.trans call.stack
  have access : FieldAccess .mul (squareEntry s) :=
    powerFieldAccess stack 32 32 32 (by decide) (by decide) (by decide)
      (args.1.trans (congrArg (· + 32#64) moved)) (args.2.1.trans (congrArg (· + 32#64) moved))
      (args.2.2.1.trans (congrArg (· + 32#64) moved)) call.stackFits call.stackAligned (call.rights.transport toward)
  have code := (call.text.transport toward).multiplication
  have destination : (squareEntry s).pc = base + 320#64 := by
    rw [show (squareEntry s).pc = _ from view.target, site, BitVec.add_assoc]
    rfl
  have working := view.status.trans live
  have actual := field_replays .mul (base + 320#64) (squareEntry s) access destination working code
  have path := toward.trans (PowerMulPath.linked actual)
  have result := field_result .mul (squareEntry s) access
  have link := result.returned.trans view.link
  have returned : (squared s).pc = base + 88#64 := by
    rw [show (squared s).pc = _ from link, site, BitVec.add_assoc]
    rfl
  have counter := (result.keeps.regs 20 (by decide : nativeSaved 20 = true)).trans ((squareSavedRegister s 1).trans index)
  have tablePtr := (result.keeps.regs 21 (by decide : nativeSaved 21 = true)).trans
    ((squareSavedRegister s 2).trans call.exponentPtr)
  exact ⟨site, live, access, code, returned, result.status.trans working, result.stack.trans stack, counter, tablePtr, path⟩

theorem callerPower_probeInput {root base table s} {scope : BorrowScope} {i : Fin 255}
    (call : PowerLoopCaller root base table s) (sq : PowerCallerSquare root base table s i)
    (permissions : ScopedPermissions scope s.mem) (outside : ∀ j : Fin 32, ¬scope.exclusive (table + BitVec.ofNat 64 j.val)) :
    PowerProbeInput (squared s) i := by
  have exponent := call.exponent.transport permissions outside sq.path
  let k : Fin 4 := ⟨i.val / 64, by have := i.isLt; omega⟩
  refine ⟨sq.squaredIndex, ?_, ?_⟩
  · rw [exponentAddress, sq.squaredTable, wordOffset]
    exact exponent.read k
  · rw [exponentAddress, sq.squaredTable, wordOffset]
    exact exponent.words k

end Crypto.Ed25519.PublicKey.ARM64
