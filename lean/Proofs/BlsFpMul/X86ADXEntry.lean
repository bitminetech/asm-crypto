import Proofs.BlsFpMul.X86ADXExit
import Proofs.BlsFpMul.X86StandardEntry

namespace Crypto.BlsFpMul.X86_64.ADX

open X86
open Crypto.Poly1305 (Word)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.FrMul (pack)
open Crypto.BlsFpMul.X86_64.StandardCall (entry)

abbrev savedSix := Crypto.BlsFpMul.X86_64.StandardCall.savedSix
abbrev entryMemory := Crypto.BlsFpMul.X86_64.StandardCall.entryMemory

structure EntryFrame (s out : Cpu) : Prop where
  memory : out.mem = entryMemory s
  live : out.ms = none
  pc : out.rip = s.rip + 48#64
  input : out.regs.get .rsi = s.regs.get .rdi
  pair : out.regs.get .rbx = s.regs.get .rsi
  output : out.regs.get .rdi = s.regs.get .rdi
  stack : out.regs.get .rsp = s.regs.get .rsp - 56#64
  zero : pack (values out) = 0

theorem entry_effect (s : Cpu) (live : s.ms = none) : EntryFrame s (execute entry s) := by
  have f := Crypto.BlsFpMul.X86_64.StandardCall.entry_effect s live
  exact ⟨f.memory, f.live, f.pc, f.input, f.pair, f.output, f.stack, f.zero⟩

end Crypto.BlsFpMul.X86_64.ADX
