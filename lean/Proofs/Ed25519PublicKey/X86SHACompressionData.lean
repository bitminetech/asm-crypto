import Proofs.Ed25519PublicKey.X86CallerSHARounds

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.X86_64 (byteView_read64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Reference.SHA512Block (roundConstant)

structure CallerSHAConstants (windows : Bool) (base : Val) (auth : Authority) (s : Cpu) : Prop where
  immutable : ∀ j < 640, ¬ auth.writable (imageBase windows base .shaBlocks + 1136#64 + BitVec.ofNat 64 j)
  words : ∀ i : Fin 80, s.mem.readSize .q (imageBase windows base .shaBlocks + 1136#64 + wordOffset i.val) = roundConstant i
  away : ∀ p, (p - (imageBase windows base .shaBlocks + 1136#64)).toNat < 640 →
    640 ≤ (p - (s.regs.get .rsp - 1416#64)).toNat

set_option maxRecDepth 8192 in
theorem publicKeySHA_preparedPath {windows base auth s final} (unpacked : CallerSHAUnpack windows base auth s final) :
    LinkedPath windows base auth s (blockPrepared (finalBlockEntry final)) := by
  have save := BlockPhase.fragment unpacked.openFrame.save
  have gate := BlockPhase.fragment unpacked.openFrame.guard
  have setup := BlockPhase.fragment unpacked.openFrame.setup
  obtain ⟨_, es, steps⟩ := save.trans (gate.trans setup)
  have joined := LinkedReplay.fromScalar (routine := .shaBlocks) (fun _ => rfl) steps
  exact unpacked.compressor.path.trans ⟨es, joined⟩

private theorem hashFarFromFrame (p frame : Val)
    (inHash : (p - (frame + 768#64)).toNat < 64) : 640 ≤ (p - frame).toNat := by
  let k := (p - (frame + 768#64)).toNat
  have reconstructed := Crypto.ARM64.Imported.address_reconstruct (frame + 768#64) p
  change frame + 768#64 + BitVec.ofNat 64 k = p at reconstructed
  rw [← reconstructed, BitVec.add_assoc, BitVec.add_comm frame, BitVec.add_sub_cancel,
    ← show BitVec.ofNat 64 768 = 768#64 from rfl, ← BitVec.ofNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by change k < 64 at inHash; omega)]
  omega

set_option maxRecDepth 8192 in
theorem publicKeySHA_compressionData {windows base auth s final}
    (unpacked : CallerSHAUnpack windows base auth s final)
    (constant : CallerSHAConstants windows base auth s)
    (hashAddr : (blockPrepared (finalBlockEntry final)).regs.get .rdi = s.regs.get .rsp - 1416#64 + 768#64) :
    CompressionInput (blockPrepared (finalBlockEntry final)) := by
  let ready := blockPrepared (finalBlockEntry final)
  let addr := imageBase windows base .shaBlocks
  have pc : ready.rip = addr + 36#64 := unpacked.input.origin
  have table : ready.rip + 1100#64 = addr + 1136#64 := by rw [pc, BitVec.add_assoc]; rfl
  refine ⟨unpacked.input.ready, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pc, BitVec.add_assoc]
    exact (unpacked.input.code.code 56 (by decide +kernel)).1
  · rw [pc, BitVec.add_assoc]
    exact (unpacked.input.code.code 179 (by decide +kernel)).1
  · intro p h
    rw [show ready.regs.get .rsp = _ from unpacked.stack]
    change (p - ready.regs.get .rdi).toNat < 64 at h
    rw [show ready.regs.get .rdi = _ from hashAddr] at h
    exact hashFarFromFrame _ _ h
  · intro p h
    rw [show ready.regs.get .rsp = _ from unpacked.stack]
    rw [table] at h
    exact constant.away _ h
  · intro i
    obtain ⟨_, steps⟩ := publicKeySHA_preparedPath unpacked
    rw [table, ← constant.words i, byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro j
    have physical := steps.keepsReadOnly (addr + 1136#64 + wordOffset i.val + BitVec.ofNat 64 j.val)
    simp only [Crypto.X86_64.byteView, Arm64.Memory.ofFn, Option.some.injEq, Prod.mk.injEq, true_and]
    apply physical
    rw [wordOffset, BitVec.add_assoc (addr + 1136#64), ← BitVec.ofNat_add]
    exact constant.immutable _ (by have := i.isLt; have := j.isLt; omega)

end Crypto.Ed25519.PublicKey.X86_64
