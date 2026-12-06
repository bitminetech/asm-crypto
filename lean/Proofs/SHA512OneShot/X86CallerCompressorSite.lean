import Proofs.SHA512OneShot.X86CallerUpdateFront
import Proofs.SHA512OneShot.X86UpdateBlocks
import Proofs.SHA512OneShot.RISCV64MessageInput

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Digest (messageBlocks)
open Crypto.SHA512Block.X86_64 (wrapperUpdateEntry updateSkippedPartial)

def callerBlockFront (s : Cpu) := updateSkippedPartial (wrapperUpdateEntry s)

structure CompressorSite (base : Val) (s t : Cpu) (m : ByteList) : Prop where
  pc : t.rip = base + 672#64
  stack : t.regs.get .rsp = s.regs.get .rsp - 336#64
  hash : t.regs.get .rdi = s.regs.get .rsp - 264#64
  source : t.regs.get .rsi = s.regs.get .rdi + BitVec.ofNat 64 m.offset
  count : t.regs.get .rdx = BitVec.ofNat 64 (messageBlocks m.bytes.data).length
  memory : t.mem = (callerBlockFront s).mem.writeSize .q (s.regs.get .rsp - 336#64) (base + 332#64)
  live : t.ms = none

private theorem callerSkipCanonical {base : Val} {s : Cpu} {m : ByteList} {extent : Nat}
    {auth : Authority} (call : CallerEntry base s m extent auth) :
    canonical ((callerBlockFront s).rip + 30#64) = true := by
  rw [show (callerBlockFront s).rip = _ from (callerUpdateFront call).pc, BitVec.add_assoc]
  have target := (codeAuthority call Crypto.SHA512SeedImage.X86_64.update 176 (by decide +kernel)).code 156
    (by decide +kernel)
  simpa only [BitVec.add_assoc] using target.1

set_option maxRecDepth 8192 in
theorem callerCompressorSite {base : Val} {s : Cpu} {m : ByteList} {extent : Nat}
    {auth : Authority} (call : CallerEntry base s m extent auth)
    (present : messageBlocks m.bytes.data ≠ []) :
    CompressorSite base s (enterFullCall (callerBlockFront s)) m := by
  let front := callerBlockFront s
  let gate := updateGate front
  let inner := enterFullCall front
  have initial := callerUpdateFront call
  have gated := updateBlockGate_effect front initial.live (fun _ => callerSkipCanonical call)
  have fits := call.memory.countFits
  have countFit : (messageBlocks m.bytes.data).length < 2^64 := by
    rw [Crypto.Reference.SHA512Digest.messageBlocks_length]
    change m.bytes.size / 128 < 2^64
    omega
  have count : front.regs.get .r12 >>> 7 = BitVec.ofNat 64 (messageBlocks m.bytes.data).length := by
    rw [show front.regs.get .r12 = _ from initial.length]
    exact Crypto.SHA512OneShot.RISCV64.fullBlocks m fits
  have positive : front.regs.get .r12 >>> 7 ≠ 0#64 := by
    intro h
    have z := congrArg BitVec.toNat (count.symm.trans h)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt countFit] at z
    exact present (List.length_eq_zero_iff.mp z)
  have pc : gate.rip = base + 311#64 := by
    rw [show gate.rip = _ from gated.pc, if_neg positive, show front.rip = _ from initial.pc, BitVec.add_assoc]
    rfl
  have native := fullCall_effect gate gated.live (by
    rw [pc, BitVec.add_assoc]
    have target := (codeAuthority call Crypto.SHA512SeedImage.X86_64.blocks 672 (by decide +kernel)).code 0
      (by decide +kernel)
    simpa only [BitVec.add_zero] using target.1)
  refine ⟨?_, ?_, native.hash.trans (gated.state.trans initial.context),
    native.input.trans (gated.source.trans initial.source), native.count.trans (gated.count.trans count),
    ?_, native.live⟩
  · rw [show inner.rip = _ from native.pc, pc, BitVec.add_assoc]
    rfl
  · rw [show inner.regs.get .rsp = _ from native.stack, show gate.regs.get .rsp = _ from gated.stack,
      show front.regs.get .rsp = _ from initial.stack, BitVec.sub_sub]
    rfl
  · rw [show inner.mem = _ from native.memory, show gate.mem = _ from gated.memory,
      show gate.regs.get .rsp = _ from gated.stack, show front.regs.get .rsp = _ from initial.stack,
      pc, BitVec.sub_sub, BitVec.add_assoc]
    rfl

end Crypto.SHA512OneShot.X86_64
