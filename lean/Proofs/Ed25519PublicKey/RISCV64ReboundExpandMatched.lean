
import Proofs.Ed25519PublicKey.RISCV64ReboundExpandPrefix
import Proofs.Ed25519PublicKey.RISCV64ReboundExpandPrune
import Proofs.Ed25519PublicKey.RISCV64PruneAdmission

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.Reference.SHA512Block (hashSeed)
open Crypto.SHA512Block.RISCV64 (wordOffset)

private abbrev expandImage := Ed25519PublicKeyImage.RISCV64.expand

structure ExpandAfterSeedMemory (base : Addr) (s : CPU) : Prop where
  text : CallerText expandImage base 138 s
  link : s.reg 1#5 = base + 78#64
  even : base.toNat % 2 = 0
  digestPtr : s.reg 8#5 = s.reg 11#5
  digest : RAMWindow (s.reg 11#5) 32
  lowRead : s.mem.canRead (s.reg 11#5) 1 = true
  highRead : s.mem.canRead (s.reg 11#5 + 31#64) 1 = true
  lowWrite : s.mem.canWrite (s.reg 11#5) 1 = true
  highWrite : s.mem.canWrite (s.reg 11#5 + 31#64) 1 = true
  stack : RAMWindow (s.reg 2#5 + 64#64) 104
  aligned : (s.reg 2#5 + 64#64).toNat % 8 = 0
  savedRead : ∀ i < 104, s.mem.canRead (s.reg 2#5 + 64#64 + BitVec.ofNat 64 i) 1 = true

theorem reboundPruneAdmission {base : Addr} {P : Addr → Prop} {s out : CPU} {seed : Vector UInt8 32}
    {events} (tail : ExpandAfterSeedMemory base s) (ran : BorrowedSailTrace P s events out)
    (sha : PhysicalSeedResult s out seed) : ExpandPruneMemory base out := by
  have pc := sha.abi.returns.trans tail.link
  have stack := sha.abi.stack
  have output : out.reg 8#5 = s.reg 11#5 := (sha.abi.saved ⟨1, by decide⟩).trans tail.digestPtr
  have write (p : Addr) (grant : s.mem.canWrite p 1 = true) : out.mem.canWrite p 1 = true := by
    unfold Arm64.Memory.canWrite
    rw [allPerm_eq_of_perm ran.permissions]
    exact grant
  refine ⟨tail.text.native ran, pc, ?_, output.symm ▸ tail.digest, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pc]
    exact forwardEven _ _ tail.even (by decide)
  · rw [output]
    exact ran.keepsRead _ _ tail.lowRead
  · rw [output]
    exact ran.keepsRead _ _ tail.highRead
  · rw [output]
    exact write _ tail.lowWrite
  · rw [output]
    exact write _ tail.highWrite
  · rw [stack]
    exact tail.stack
  · rw [stack]
    exact tail.aligned
  · intro j fit
    rw [stack]
    exact ran.keepsRead _ _ (tail.savedRead j fit)

def reboundHashEntry (s : CPU) := expandHashEntry (expandSave s)

structure ReboundExpandEntry (base shaBase : Addr) (scope : BorrowScope) (s : CPU)
    (seed : Vector UInt8 32) where
  prelude : ExpandSetupPlacement s
  sha : ReboundSeedCall shaBase (reboundHashEntry s) seed scope
  tail : ExpandAfterSeedMemory base (reboundHashEntry s)
  rights : ScopedPermissions scope s.mem

theorem branchRegisters {a b s t : CPU} {seedS seedT : Vector UInt8 32}
    (shaS : PhysicalSeedResult a s seedS) (shaT : PhysicalSeedResult b t seedT)
    (prelude : PublicFlow [0, 2, 10, 11] a b) (left : a.reg 8#5 = a.reg 11#5)
    (right : b.reg 8#5 = b.reg 11#5) (pc : s.pc = t.pc) :
    PublicFlow [0, 2, 8] s t := by
  refine ⟨pc, ?_⟩
  intro r member
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact shaS.abi.stack.trans ((prelude.regs _ (by decide)).trans shaT.abi.stack.symm)
  · exact (shaS.abi.saved ⟨1, by decide⟩).trans
      (left.trans ((prelude.regs 11#5 (by decide)).trans (right.symm.trans (shaT.abi.saved ⟨1, by decide⟩).symm)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2300000 in
theorem reboundExpand_matched {base shaBase : Addr} {scope : BorrowScope} {s t : CPU}
    {seedS seedT : Vector UInt8 32} (a : ReboundExpandEntry base shaBase scope s seedS)
    (b : ReboundExpandEntry base shaBase scope t seedT) (same : PublicFlow [0, 2, 10, 11] s t) :
    ∃ events outS outT, BorrowedSailTrace scope.protected s events outS ∧
      BorrowedSailTrace scope.protected t events outT ∧
      (∀ i : Fin 32, outS.mem.read8 ((reboundHashEntry s).reg 11#5 + BitVec.ofNat 64 i.val) =
        (prunedBytes (hashSeed seedS))[i.val].toBitVec) ∧
      (∀ i : Fin 32, outT.mem.read8 ((reboundHashEntry t).reg 11#5 + BitVec.ofNat 64 i.val) =
        (prunedBytes (hashSeed seedT))[i.val].toBitVec) ∧ events.length ≤ 45232 := by
  obtain ⟨first, preS, preT, calls, preCount⟩ := reboundExpandSetup_matched a.prelude b.prelude a.rights b.rights same
  have prePublic : PublicFlow [0, 2, 10, 11] (reboundHashEntry s) (reboundHashEntry t) := calls
  obtain ⟨digest, hs, ht, hashS, hashT, resultS, resultT, digestCount⟩ :=
    reboundSeed_matched a.sha b.sha (prePublic.regs 2#5 (by decide))
      (prePublic.regs 10#5 (by decide)) (prePublic.regs 11#5 (by decide))
  have beforeS := preS.append hashS
  have beforeT := preT.append hashT
  have ampS := reboundPruneAdmission a.tail hashS resultS.native
  have ampT := reboundPruneAdmission b.tail hashT resultT.native
  have pub := branchRegisters resultS.native resultT.native prePublic a.tail.digestPtr b.tail.digestPtr
    (ampS.origin.trans ampT.origin.symm)
  obtain ⟨last, pruneS, pruneT, pruneCount⟩ := reboundPrune_matched
    (ed25519Prune_fromMemory ampS) (ed25519Prune_fromMemory ampT)
    (a.rights.preserved beforeS.permissions) (b.rights.preserved beforeT.permissions) pub
  refine ⟨_, _, _, beforeS.append pruneS, beforeT.append pruneT,
    reboundPrune_reference resultS.native ((resultS.native.abi.saved ⟨1, by decide⟩).trans a.tail.digestPtr),
    reboundPrune_reference resultT.native ((resultT.native.abi.saved ⟨1, by decide⟩).trans b.tail.digestPtr), ?_⟩
  simp only [List.length_append]
  omega

end Crypto.Ed25519.PublicKey.RISCV64
