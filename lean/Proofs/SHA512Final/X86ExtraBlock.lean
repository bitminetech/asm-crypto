import Proofs.SHA512Final.X86Borrow

namespace Crypto.SHA512Final.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Reference.SHA512Final (Input)
open Crypto.SHA512Blocks.X86_64 (Subcall returned CompressorResult)
open Crypto.SHA512Blocks.X86_64.Caller (digestCore digestBufferOffset pathKeepsByte)
open Crypto.X86_64 (savedReg)

structure Extra (base : Val) (a : Authority) (s : Cpu) (input : Input) : Prop where
  placed : FinalDigestDispatch base a s (selected s input) true
  borrow : Subcall (digestCore true (selected s input)) 1#64

set_option maxRecDepth 8192 in
theorem extra_block {base a s input} (entry : BorrowEntry base a s input)
    (long : 112 ≤ input.count.toNat % 128) : Extra base a s input := by
  have choose := selection entry.toEntry
  have pc : (selected s input).rip = base + BitVec.ofNat 64 (digestBufferOffset true) :=
    choose.cursor.trans (congrArg (base + ·) (if_neg (Nat.not_lt_of_ge long)))
  have state : FinalDigestInput base s (selected s input) true :=
    ⟨choose.text, pc, choose.live, choose.stack, choose.context, choose.buffer⟩
  have exec : canonical (base + 288#64) = true := entry.canonicalImage _
    (caller_region_contains_offset _ entry.imageValid 288 (by change 288 < 2064; decide))
  have dispatch := digest_dispatch entry.toGeometry exec state
  have text (p : Val) (within : (blockImage base).Contains p) :
      (selected s input).mem.read p = s.mem.read p :=
    pathKeepsByte choose.path p (entry.imageImmutable p within)
  exact ⟨dispatch, borrow_compression entry dispatch text⟩

private theorem stepStack (sp : Val) : sp - 64#64 + 8#64 = sp - 56#64 := by bv_omega

structure ExtraReturn (base : Val) (s out : Cpu) : Prop where
  live : out.ms = none
  pc : out.rip = base + 95#64
  stack : out.regs.get .rsp = s.regs.get .rsp - 56#64
  state : out.regs.get .rbx = s.regs.get .rdi
  digest : out.regs.get .rbp = s.regs.get .rsi
  buffer : out.regs.get .r12 = s.regs.get .rdi + 72#64

private theorem assemble_extra_return {base : Val} {s core back : Cpu}
    {blocks : List Crypto.Reference.SHA512Block.Block} (result : CompressorResult core back blocks)
    (ret : core.mem.readSize .q (core.regs.get .rsp) = base + 95#64)
    (sp : core.regs.get .rsp = s.regs.get .rsp - 64#64)
    (ctx : core.regs.get .rbx = s.regs.get .rdi)
    (out : core.regs.get .rbp = s.regs.get .rsi)
    (buf : core.regs.get .r12 = s.regs.get .rdi + 72#64) :
    ExtraReturn base s back :=
  ⟨result.live, result.cursor.trans ret,
    result.stack.trans ((congrArg (· + 8#64) sp).trans (stepStack _)),
    (result.saved 0).trans ctx, (result.saved 1).trans out, (result.saved 2).trans buf⟩

set_option maxRecDepth 8192 in
theorem extra_return {base a s input} (entry : BorrowEntry base a s input)
    (long : 112 ≤ input.count.toNat % 128) :
    ExtraReturn base s (returned 1 (digestCore true (selected s input))) := by
  have phase := extra_block entry long
  have choose := selection entry.toEntry
  exact assemble_extra_return phase.borrow.result phase.placed.ret phase.placed.geometry.stack
    ((phase.placed.preserved .rbx (by simp)).trans choose.context)
    ((phase.placed.preserved .rbp (by simp)).trans choose.output)
    ((phase.placed.preserved .r12 (by simp)).trans choose.buffer)

end Crypto.SHA512Final.X86_64
