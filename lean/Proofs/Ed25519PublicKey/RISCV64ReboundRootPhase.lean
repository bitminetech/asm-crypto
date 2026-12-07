import Proofs.Ed25519PublicKey.RISCV64ReboundRootOpen
import Proofs.Ed25519PublicKey.RISCV64ReboundExpandABI
import Proofs.Ed25519PublicKey.RISCV64NativeFramePreservation

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Instruction)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Baseline (BorrowScope)
open Crypto.Reference.SHA512Block (hashSeed)

theorem expandDest_stack (s : CPU) :
    (publicKeyExpandEntry s).reg 10#5 = (publicKeyExpandEntry s).reg 2#5 := by
  simp (config := {decide := true}) [publicKeyExpandEntry, execute, publicKeyExpandCall,
    Crypto.Poly1305.RISCV64.scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

theorem rootExpandReturnAddress (s : CPU) :
    (publicKeyExpandEntry s).reg 1#5 = s.pc + 38#64 := by
  rw [reboundRootLink, show (publicKeySaved s).pc = s.pc + 28#64 from (caller_enter_execution s 192).2.1,
    BitVec.add_assoc]
  rfl

theorem rootExpandReturnEven (s : CPU) (even : s.pc.toNat % 2 = 0) :
    ((publicKeyExpandEntry s).reg 1#5).toNat % 2 = 0 := by
  rw [rootExpandReturnAddress]
  exact forwardEven s.pc 38 even (by decide)

private theorem reboundPoint_afterExpansion {base : Addr} {scope : BorrowScope}
    {s t entryS entryT outS outT : CPU} {seedS seedT : Vector UInt8 32} {prior : List (List Access)}
    (a : CallerText publicKeyInstructions base 96 s) (b : CallerText publicKeyInstructions base 96 t)
    (rs : ScopedPermissions scope s.mem) (rt : ScopedPermissions scope t.mem)
    (ranS : BorrowedSailTrace scope.protected s prior outS) (ranT : BorrowedSailTrace scope.protected t prior outT)
    (gotS : FullExpansionResult entryS outS seedS) (gotT : FullExpansionResult entryT outT seedT)
    (link : entryS.reg 1#5 = base + 38#64) (even : (entryS.reg 1#5).toNat % 2 = 0)
    (sameLink : entryS.reg 1#5 = entryT.reg 1#5)
    (sameStack : entryS.reg 2#5 = entryT.reg 2#5) :
    ∃ events, BorrowedSailTrace scope.protected outS events (reboundPointEntry outS) ∧
      BorrowedSailTrace scope.protected outT events (reboundPointEntry outT) ∧
      PublicFlow [0, 2, 10, 11, 12] (reboundPointEntry outS) (reboundPointEntry outT) ∧ events.length ≤ 128 := by
  have stages : PublicFlow [0, 2] outS outT := by
    refine ⟨gotS.abi.returns.trans (sameLink.trans gotT.abi.returns.symm), ?_⟩
    intro r member
    rcases List.mem_cons.mp member with z | z
    · subst r
      simp [CPU.reg]
    · have two : r = 2#5 := by simpa using z
      subst r
      exact gotS.abi.stack.trans (sameStack.trans gotT.abi.stack.symm)
  exact reboundPoint_matched (a.native ranS) (b.native ranT)
    (rs.preserved ranS.permissions) (rt.preserved ranT.permissions)
    (gotS.abi.returns.trans link) (gotS.abi.returns.symm ▸ even) stages

private theorem reboundExpand_fromRoot {base shaBase : Addr} {scope : BorrowScope} {s t : CPU}
    {seedS seedT : Vector UInt8 32}
    (a : ReboundExpandEntry base shaBase scope (publicKeyExpandEntry s) seedS)
    (b : ReboundExpandEntry base shaBase scope (publicKeyExpandEntry t) seedT)
    (encS : ExpandSeedPlacement (expandSave (publicKeyExpandEntry s)) seedS)
    (encT : ExpandSeedPlacement (expandSave (publicKeyExpandEntry t)) seedT)
    (evenS : s.pc.toNat % 2 = 0) (evenT : t.pc.toNat % 2 = 0)
    (visible : PublicFlow [0, 1, 2, 8, 10, 11] (publicKeyExpandEntry s) (publicKeyExpandEntry t)) :
    ∃ events outS outT, BorrowedSailTrace scope.protected (publicKeyExpandEntry s) events outS ∧
      BorrowedSailTrace scope.protected (publicKeyExpandEntry t) events outT ∧
      FullExpansionResult (publicKeyExpandEntry s) outS seedS ∧
      FullExpansionResult (publicKeyExpandEntry t) outT seedT ∧ events.length ≤ 45232 := by
  have expandVisible : PublicFlow [0, 2, 10, 11] (publicKeyExpandEntry s) (publicKeyExpandEntry t) :=
    ⟨visible.pc, fun r belongs => visible.regs r (by simp at belongs ⊢; tauto)⟩
  exact fullReboundExpand_matched a b expandVisible encS encT (expandDest_stack s) (expandDest_stack t)
    (rootExpandReturnEven s evenS) (rootExpandReturnEven t evenT)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem reboundRootThroughPoint_matched {base shaBase : Addr} {scope : BorrowScope} {s t : CPU}
    {seedS seedT : Vector UInt8 32}
    (entryS : PublicKeyEntryMemory s) (entryT : PublicKeyEntryMemory t)
    (rightsS : ScopedPermissions scope s.mem) (rightsT : ScopedPermissions scope t.mem)
    (pc : s.pc = base) (same : PublicFlow [0, 2, 10, 11] s t)
    (expS : ReboundExpandEntry (base + 880#64) shaBase scope (publicKeyExpandEntry s) seedS)
    (expT : ReboundExpandEntry (base + 880#64) shaBase scope (publicKeyExpandEntry t) seedT)
    (encS : ExpandSeedPlacement (expandSave (publicKeyExpandEntry s)) seedS)
    (encT : ExpandSeedPlacement (expandSave (publicKeyExpandEntry t)) seedT) :
    ∃ events outS outT,
      BorrowedSailTrace scope.protected s events (reboundPointEntry outS) ∧
      BorrowedSailTrace scope.protected t events (reboundPointEntry outT) ∧
      FullExpansionResult (publicKeyExpandEntry s) outS seedS ∧
      FullExpansionResult (publicKeyExpandEntry t) outT seedT ∧
      PublicFlow [0, 2, 10, 11, 12] (reboundPointEntry outS) (reboundPointEntry outT) ∧
      events.length ≤ 45488 := by
  obtain ⟨head, a, b, visible, countHead⟩ := reboundRootExpandEntry_matched entryS entryT rightsS rightsT same
  obtain ⟨middle, outS, outT, c, d, gotS, gotT, countMid⟩ :=
    reboundExpand_fromRoot expS expT encS encT entryS.pcEven entryT.pcEven visible
  have beforeS := a.append c
  have beforeT := b.append d
  have textS : CallerText publicKeyInstructions base 96 s := ⟨pc ▸ entryS.text, pc ▸ entryS.textRAM,
    pc ▸ entryS.executable, by decide +kernel⟩
  have pcT := same.pc.symm.trans pc
  have textT : CallerText publicKeyInstructions base 96 t := ⟨pcT ▸ entryT.text, pcT ▸ entryT.textRAM,
    pcT ▸ entryT.executable, by decide +kernel⟩
  have returnAddress := (rootExpandReturnAddress s).trans (congrArg (· + 38#64) pc)
  obtain ⟨tail, e, f, called, countTail⟩ := reboundPoint_afterExpansion textS textT rightsS rightsT
    beforeS beforeT gotS gotT returnAddress (rootExpandReturnEven s entryS.pcEven)
    (visible.regs 1#5 (by decide)) (visible.regs 2#5 (by decide))
  exact ⟨_, _, _, beforeS.append e, beforeT.append f, gotS, gotT, called, by
    simp only [List.length_append]
    omega⟩

end Crypto.Ed25519.PublicKey.RISCV64
