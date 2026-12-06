import Proofs.Ed25519PublicKey.RISCV64SHAExpansionFrame
import Proofs.Ed25519PublicKey.RISCV64NativeFramePreservation

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey (CallerGeometry)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

private abbrev topImage := publicKeyInstructions
private abbrev pointImage := Ed25519PublicKeyImage.RISCV64.point_mul

structure CallerPointDispatch (s : CPU) (seed : Vector UInt8 32) where
  setup : SegmentAccess publicKeySaveImage publicKeySaveCode s (publicKeySaved s)
  expand : SegmentAccess publicKeyExpandImage publicKeyExpandCall (publicKeySaved s) (publicKeyExpandEntry s)
  inputs : ExpandInvocation (publicKeyExpandEntry s) seed
  expansion : ExpandPlacement (publicKeyExpandEntry s)
  multiply : SegmentAccess publicKeyMultiplyImage publicKeyMultiplyCall (publicKeyExpanded s) (publicKeyMultiplyEntry s)
  path : BorrowedPhase (publicKeyScope s).protected s (publicKeyMultiplyEntry s)
  pc : (publicKeyMultiplyEntry s).pc = s.pc + 2752#64
  text : CallerText pointImage (s.pc + 2752#64) 386 (publicKeyMultiplyEntry s)
  stack : (publicKeyMultiplyEntry s).reg 2#5 = (s.reg 2#5 - 1664#64) + 1360#64
  table : (publicKeyMultiplyEntry s).reg 12#5 = s.pc + 6448#64
  permissions : ∀ p, (publicKeyMultiplyEntry s).mem.perm p = s.mem.perm p
  readable : ∀ p n, s.mem.canRead p n = true → (publicKeyMultiplyEntry s).mem.canRead p n = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2300000 in
noncomputable def publicKeyMultiply_dispatch {s : CPU} {seed : Vector UInt8 32} (call : CallerSHAInitialization s)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (rights : ScopedPermissions (publicKeyScope s) s.mem)
    (bytes : ∀ j : Fin 32, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec)
    (wrapped : CallerSHAWrapper s (expandSeedHashEntry (publicKeyExpandEntry s)) seed)
    (stackRead : ∀ j < 1664, s.mem.canRead ((s.reg 2#5 - 1664#64) + BitVec.ofNat 64 j) 1 = true)
    (point : CallerText pointImage (s.pc + 2752#64) 386 s) :
    CallerPointDispatch s seed := by
  let saved := publicKeySaved s
  let expand := publicKeyExpandEntry s
  let expanded := publicKeyExpanded s
  let target := publicKeyMultiplyEntry s
  let frame := s.reg 2#5 - 1664#64
  let caller := call.expand.entry
  let setup := publicKeySave_fromEntry s caller
  let first := publicKeyExpandCall_fromEntry s caller
  have source : CallerText topImage s.pc 96 s := ⟨caller.text, caller.textRAM, caller.executable, by decide +kernel⟩
  have init := (publicKeyExpand_pruneMemory call geometry rights bytes wrapped stackRead).1
  let place := Classical.choice (publicKeyExpand_pruneMemory call geometry rights bytes wrapped stackRead).2
  have abi := publicKeyExpand_abiFromCaller call geometry bytes wrapped
  have before : BorrowedPhase (publicKeyScope s).protected s expanded := by
    have a := borrowedSegmentFromPermissions setup (by decide +kernel) (by decide +kernel) publicKeySave_decode rights
    have b := borrowedSegmentFromPermissions first (by decide +kernel) (by decide +kernel) publicKeyExpand_decode
      (rights.preserved a.permissions)
    have entered := a.trans b
    have body := expandExecution_borrowed expand place (rights.preserved entered.permissions)
      (fun scope => BorrowedPhase.fromSeed (seedWrapper_borrowed _ seed wrapped.input wrapped.placement) scope)
    exact entered.trans body
  have topText : CallerText topImage s.pc 96 expanded := by
    obtain ⟨_, schedule⟩ := before
    exact source.native schedule
  have pc : expanded.pc = s.pc + 38#64 := publicKey_afterExpand s abi.returns
  have even : expanded.pc.toNat % 2 = 0 := by rw [pc]; exact forwardEven s.pc 38 caller.pcEven (by decide)
  have split : topImage.take 18 ++ publicKeyMultiplyImage ++ topImage.drop 23 = topImage := by decide +kernel
  have multiply : SegmentAccess publicKeyMultiplyImage publicKeyMultiplyCall expanded target :=
    segmentFromLoadedText s.pc (topImage.take 18) publicKeyMultiplyImage (topImage.drop 23) publicKeyMultiplyCall
      pc even (by rw [split]; exact topText.loaded) 96 topText.ram topText.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)
  have next := borrowedSegmentFromPermissions multiply (by decide +kernel) (by decide +kernel)
    publicKeyMultiply_decode (rights.preserved before.permissions)
  have traced := before.trans next
  have targetText : CallerText pointImage (s.pc + 2752#64) 386 target := by
    obtain ⟨_, path⟩ := traced
    exact point.native path
  have table : target.reg 12#5 = s.pc + 6448#64 := by
    rw [show target.reg 12#5 = _ from (publicKeyMultiply_callArgs s).2.2.1, pc, BitVec.add_assoc]
    rfl
  have stack : target.reg 2#5 = frame + 1360#64 := by
    rw [show target.reg 2#5 = _ from publicKeyMultiply_entryStack s, show expanded.reg 2#5 = _ from abi.stack,
      show expand.reg 2#5 = _ from publicKeyExpand_entryStack s, reservedStack]
    simp only [frame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have targetPC : target.pc = s.pc + 2752#64 := by
    rw [show target.pc = _ from (top_multiply s).1, pc, BitVec.add_assoc]
    rfl
  refine ⟨setup, first, init, place, multiply, traced, targetPC, targetText, stack, table, traced.permissions, ?_⟩
  intro p n allowed
  obtain ⟨_, run⟩ := traced
  exact run.keepsRead p n allowed

end Crypto.Ed25519.PublicKey.RISCV64
